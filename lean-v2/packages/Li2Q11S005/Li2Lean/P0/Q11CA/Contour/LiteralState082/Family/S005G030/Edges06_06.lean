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

def q11EdgeS005G030082P06U : Rat := ((-23734535007154031796039 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082P06LogArgument : Rat := ((708613105525878115377986809668737000096089521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082P06AtanArgument : Rat := ((-27001746310755440041 : Rat) / 13712651675000000000)
theorem q11EdgeS005G030082P06U_exact : q11EdgeS005G030082X - pinnedEdge 6 = q11EdgeS005G030082P06U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (32 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (-23734535007154031796039 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 6) = N3.frac (-23734535007154031796039) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P06U = N3.frac (-23734535007154031796039) (23413567211923171445000) := by simp only [q11EdgeS005G030082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-23734535007154031796039 : Int) * 23413567211923171445000 = (-23734535007154031796039 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 6) = q11EdgeS005G030082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P06LogArgument_exact : q11EdgeS005G030082P06U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P06LogArgument := by
  have hBridge1 : q11EdgeS005G030082P06U = N3.frac (-23734535007154031796039) (23413567211923171445000) := by simp only [q11EdgeS005G030082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-23734535007154031796039 : Int) * (-23734535007154031796039 : Int) * (548195129587243791871419225306863388025000000 : Int) = (563328152005820236159581184668737000096089521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P06U * q11EdgeS005G030082P06U) = N3.frac (563328152005820236159581184668737000096089521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06U ^ 2) = (q11EdgeS005G030082P06U * q11EdgeS005G030082P06U) := pow_two q11EdgeS005G030082P06U
  have hBridge8 : (q11EdgeS005G030082P06U ^ 2) = N3.frac (563328152005820236159581184668737000096089521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((563328152005820236159581184668737000096089521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (708613105525878115377986809668737000096089521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P06U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P06LogArgument = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (708613105525878115377986809668737000096089521 : Int) * 548195129587243791871419225306863388025000000 = (708613105525878115377986809668737000096089521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P06U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P06AtanArgument_exact : q11EdgeS005G030082P06U / q11EdgeS005G030082Y = q11EdgeS005G030082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P06U = N3.frac (-23734535007154031796039) (23413567211923171445000) := by simp only [q11EdgeS005G030082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13712651675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-23734535007154031796039 : Int) * 4682713442384634289 * (13712651675000000000 : Int) = (-27001746310755440041 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P06U / q11EdgeS005G030082Y) = N3.frac (-27001746310755440041) (13712651675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P06AtanArgument = N3.frac (-27001746310755440041) (13712651675000000000) := by simp only [q11EdgeS005G030082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (13712651675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13712651675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-27001746310755440041 : Int) * 13712651675000000000 = (-27001746310755440041 : Int) * 13712651675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P06U / q11EdgeS005G030082Y) = q11EdgeS005G030082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P06LogK : Int := 0
def q11EdgeS005G030082P06LogDown : Rat := ((1421260983669 : Rat) / 1099511627776)
def q11EdgeS005G030082P06LogUp : Rat := ((710630491835 : Rat) / 549755813888)
def q11EdgeS005G030082P06LogY : Rat := ((321749355893 : Rat) / 2520772611445)
theorem q11EdgeS005G030082P06LogK_exact : logRed q11EdgeS005G030082P06LogArgument = q11EdgeS005G030082P06LogK := by
  have hBridge1 : q11EdgeS005G030082P06LogArgument = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-232094131903489275778959903853653248194707119 : Int) * 708613105525878115377986809668737000096089521 + (300011683260112152941496577001794131462420232 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P06LogArgument.num = (708613105525878115377986809668737000096089521 : Int) ∧ q11EdgeS005G030082P06LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (-232094131903489275778959903853653248194707119) (300011683260112152941496577001794131462420232) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 708613105525878115377986809668737000096089521 := by decide +kernel
  have hInt6 : (708613105525878115377986809668737000096089521 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 708613105525878115377986809668737000096089521 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 548195129587243791871419225306863388025000000 := by decide +kernel
  have hInt9 : (548195129587243791871419225306863388025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 548195129587243791871419225306863388025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (708613105525878115377986809668737000096089521 : Int) * 1 * (548195129587243791871419225306863388025000000 : Int) = (708613105525878115377986809668737000096089521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P06LogArgument / pow2z (0 : Int)) = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (708613105525878115377986809668737000096089521 : Int) * 3 ≤ (4 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 548195129587243791871419225306863388025000000 ≤ (708613105525878115377986809668737000096089521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 708613105525878115377986809668737000096089521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G030082P06LogDown_exact : rdn (q11EdgeS005G030082P06LogArgument / pow2z q11EdgeS005G030082P06LogK) = q11EdgeS005G030082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogArgument = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (708613105525878115377986809668737000096089521 : Int) * 1 * (548195129587243791871419225306863388025000000 : Int) = (708613105525878115377986809668737000096089521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P06LogArgument / pow2z q11EdgeS005G030082P06LogK) = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (548195129587243791871419225306863388025000000 : Nat) := by decide +kernel
  have hInt17 : (1421260983669 : Int) * 548195129587243791871419225306863388025000000 ≤ (708613105525878115377986809668737000096089521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (708613105525878115377986809668737000096089521 : Int) * 1099511627776 < ((1421260983669 : Int)+1) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082P06LogArgument / pow2z q11EdgeS005G030082P06LogK)) = N3.frac (1421260983669) 1099511627776 := root129_rdn_cert (1421260983669 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P06LogDown = N3.frac (1421260983669) (1099511627776) := by simp only [q11EdgeS005G030082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1421260983669 : Int) * 1099511627776 = (1421260983669 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082P06LogArgument / pow2z q11EdgeS005G030082P06LogK)) = q11EdgeS005G030082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P06LogUp_exact : rup (q11EdgeS005G030082P06LogArgument / pow2z q11EdgeS005G030082P06LogK) = q11EdgeS005G030082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G030082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogArgument = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (708613105525878115377986809668737000096089521 : Int) * 1 * (548195129587243791871419225306863388025000000 : Int) = (708613105525878115377986809668737000096089521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P06LogArgument / pow2z q11EdgeS005G030082P06LogK) = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (548195129587243791871419225306863388025000000 : Nat) := by decide +kernel
  have hInt17 : ((1421260983670 : Int)-1) * 548195129587243791871419225306863388025000000 < (708613105525878115377986809668737000096089521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (708613105525878115377986809668737000096089521 : Int) * 1099511627776 ≤ (1421260983670 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082P06LogArgument / pow2z q11EdgeS005G030082P06LogK)) = N3.frac (1421260983670) 1099511627776 := root129_rup_cert (1421260983670 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P06LogUp = N3.frac (710630491835) (549755813888) := by simp only [q11EdgeS005G030082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1421260983670 : Int) * 549755813888 = (710630491835 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082P06LogArgument / pow2z q11EdgeS005G030082P06LogK)) = q11EdgeS005G030082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P06LogY_exact : logCoordinate q11EdgeS005G030082P06LogDown = q11EdgeS005G030082P06LogY := by
  have hBridge1 : q11EdgeS005G030082P06LogDown = N3.frac (1421260983669) (1099511627776) := by simp only [q11EdgeS005G030082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421260983669 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (321749355893 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P06LogDown - (1 : Rat)) = N3.frac (321749355893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1421260983669 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2520772611445 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P06LogDown + (1 : Rat)) = N3.frac (2520772611445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (321749355893 : Int) * 1099511627776 * (2520772611445 : Int) = (321749355893 : Int) * 1099511627776 * (2520772611445 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P06LogDown - (1 : Rat)) / (q11EdgeS005G030082P06LogDown + (1 : Rat))) = N3.frac (321749355893) (2520772611445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P06LogDown = ((q11EdgeS005G030082P06LogDown - (1 : Rat)) / (q11EdgeS005G030082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P06LogDown = N3.frac (321749355893) (2520772611445) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (321749355893 : Int) * 2520772611445 = (321749355893 : Int) * 2520772611445 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P06LogDown = q11EdgeS005G030082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P06LogH0 : Rat := ((1031210205067227015371301605388667648993255855173870932798528840931238571970617171139543257198555495865342268416744971780288516 : Rat) / 1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875)
def q11EdgeS005G030082P06LogH1 : Rat := ((54332226139916361376406810629646784121909818047982847819395668346002305131582989145350852070597685409 : Rat) / 161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875)
def q11EdgeS005G030082P06LogH2 : Rat := ((5139916388316674635189895047798321259795172310247436959479880319568726224416 : Rat) / 25400205115719652058431995852689857939751359571426965002829781358910599046875)
def q11EdgeS005G030082P06LogH3 : Rat := ((4048655673279470762794450667314439480553635915024063 : Rat) / 27981302120954358020084708378139754400037203626633125)
def q11EdgeS005G030082P06LogH4 : Rat := ((70828943976881737759315316 : Rat) / 629075161302513249553814475)
def q11EdgeS005G030082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P06LogP1 : Rat := ((103522648017560373827449 : Rat) / 6354294558611244944988025)
def q11EdgeS005G030082P06LogP2 : Rat := ((10716938652567696797283197858863755841625847601 : Rat) / 40377059337596476219458453648109313708567393400625)
def q11EdgeS005G030082P06LogP3 : Rat := ((1109445867955553420740802182897192764200210062778802165712181144599849 : Rat) / 256567728441612647054868644976665231714660197691181464675048296554652515625)
def q11EdgeS005G030082P06LogP4 : Rat := ((114852774082899520603164103101286851805890298883463829388108596704018053639270860101677455201 : Rat) / 1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625)
def q11EdgeS005G030082P06LogP5 : Rat := ((11889863305224387538785366697024099160765933582691480515884451939250832038533554081745837621486200207293258601612249 : Rat) / 10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625)
def q11EdgeS005G030082P06LogP6 : Rat := ((1230870133923651276590272460049185715659001212010279615926664245625627531174123379231698875697953332134389127041558902469721030454330822801 : Rat) / 65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625)
theorem q11EdgeS005G030082P06LogH6_exact : hsum (q11EdgeS005G030082P06LogY ^ 2) 6 0 = q11EdgeS005G030082P06LogH6 := by
  have hBridge1 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge8 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P06LogH5_exact : hsum (q11EdgeS005G030082P06LogY ^ 2) 5 1 = q11EdgeS005G030082P06LogH5 := by
  have hBridge1 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge8 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103522648017560373827449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6354294558611244944988025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH6)) = q11EdgeS005G030082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 5 0 q11EdgeS005G030082P06LogH6 q11EdgeS005G030082P06LogH5 q11EdgeS005G030082P06LogH6_exact hBridge32
theorem q11EdgeS005G030082P06LogH4_exact : hsum (q11EdgeS005G030082P06LogY ^ 2) 4 2 = q11EdgeS005G030082P06LogH4 := by
  have hBridge1 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge8 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogH4 = N3.frac (70828943976881737759315316) (629075161302513249553814475) := by simp only [q11EdgeS005G030082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69897240144723694394868275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103522648017560373827449 : Int) * (1 : Int) * (69897240144723694394868275 : Int) = (103522648017560373827449 : Int) * 6354294558611244944988025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH5) = N3.frac (103522648017560373827449) (69897240144723694394868275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69897240144723694394868275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (629075161302513249553814475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69897240144723694394868275 + (103522648017560373827449 : Int) * 9) * (629075161302513249553814475 : Int) = (70828943976881737759315316 : Int) * 9 * 69897240144723694394868275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH5)) = N3.frac (70828943976881737759315316) (629075161302513249553814475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (629075161302513249553814475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (629075161302513249553814475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (70828943976881737759315316 : Int) * 629075161302513249553814475 = (70828943976881737759315316 : Int) * 629075161302513249553814475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH5)) = q11EdgeS005G030082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 4 1 q11EdgeS005G030082P06LogH5 q11EdgeS005G030082P06LogH4 q11EdgeS005G030082P06LogH5_exact hBridge32
theorem q11EdgeS005G030082P06LogH3_exact : hsum (q11EdgeS005G030082P06LogY ^ 2) 3 3 = q11EdgeS005G030082P06LogH3 := by
  have hBridge1 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge8 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogH3 = N3.frac (4048655673279470762794450667314439480553635915024063) (27981302120954358020084708378139754400037203626633125) := by simp only [q11EdgeS005G030082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P06LogH4 = N3.frac (70828943976881737759315316) (629075161302513249553814475) := by simp only [q11EdgeS005G030082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (629075161302513249553814475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3997328874422051145726386911162822057148171946661875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103522648017560373827449 : Int) * (70828943976881737759315316 : Int) * (3997328874422051145726386911162822057148171946661875 : Int) = (7332399836774231009723393735945346200780566908884 : Int) * 6354294558611244944988025 * 629075161302513249553814475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH4) = N3.frac (7332399836774231009723393735945346200780566908884) (3997328874422051145726386911162822057148171946661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3997328874422051145726386911162822057148171946661875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27981302120954358020084708378139754400037203626633125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3997328874422051145726386911162822057148171946661875 + (7332399836774231009723393735945346200780566908884 : Int) * 7) * (27981302120954358020084708378139754400037203626633125 : Int) = (4048655673279470762794450667314439480553635915024063 : Int) * 7 * 3997328874422051145726386911162822057148171946661875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH4)) = N3.frac (4048655673279470762794450667314439480553635915024063) (27981302120954358020084708378139754400037203626633125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27981302120954358020084708378139754400037203626633125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27981302120954358020084708378139754400037203626633125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4048655673279470762794450667314439480553635915024063 : Int) * 27981302120954358020084708378139754400037203626633125 = (4048655673279470762794450667314439480553635915024063 : Int) * 27981302120954358020084708378139754400037203626633125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH4)) = q11EdgeS005G030082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 3 2 q11EdgeS005G030082P06LogH4 q11EdgeS005G030082P06LogH3 q11EdgeS005G030082P06LogH4_exact hBridge32
theorem q11EdgeS005G030082P06LogH2_exact : hsum (q11EdgeS005G030082P06LogY ^ 2) 2 4 = q11EdgeS005G030082P06LogH2 := by
  have hBridge1 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge8 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogH2 = N3.frac (5139916388316674635189895047798321259795172310247436959479880319568726224416) (25400205115719652058431995852689857939751359571426965002829781358910599046875) := by simp only [q11EdgeS005G030082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P06LogH3 = N3.frac (4048655673279470762794450667314439480553635915024063) (27981302120954358020084708378139754400037203626633125) := by simp only [q11EdgeS005G030082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27981302120954358020084708378139754400037203626633125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25400205115719652058431995852689857939751359571426965002829781358910599046875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103522648017560373827449 : Int) * (4048655673279470762794450667314439480553635915024063 : Int) * (25400205115719652058431995852689857939751359571426965002829781358910599046875 : Int) = (59875365172744223503495877260349671844900395962043958913924047786606415041 : Int) * 6354294558611244944988025 * 27981302120954358020084708378139754400037203626633125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH3) = N3.frac (59875365172744223503495877260349671844900395962043958913924047786606415041) (25400205115719652058431995852689857939751359571426965002829781358910599046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25400205115719652058431995852689857939751359571426965002829781358910599046875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25400205115719652058431995852689857939751359571426965002829781358910599046875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 25400205115719652058431995852689857939751359571426965002829781358910599046875 + (59875365172744223503495877260349671844900395962043958913924047786606415041 : Int) * 5) * (25400205115719652058431995852689857939751359571426965002829781358910599046875 : Int) = (5139916388316674635189895047798321259795172310247436959479880319568726224416 : Int) * 5 * 25400205115719652058431995852689857939751359571426965002829781358910599046875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH3)) = N3.frac (5139916388316674635189895047798321259795172310247436959479880319568726224416) (25400205115719652058431995852689857939751359571426965002829781358910599046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25400205115719652058431995852689857939751359571426965002829781358910599046875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25400205115719652058431995852689857939751359571426965002829781358910599046875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5139916388316674635189895047798321259795172310247436959479880319568726224416 : Int) * 25400205115719652058431995852689857939751359571426965002829781358910599046875 = (5139916388316674635189895047798321259795172310247436959479880319568726224416 : Int) * 25400205115719652058431995852689857939751359571426965002829781358910599046875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH3)) = q11EdgeS005G030082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 2 3 q11EdgeS005G030082P06LogH3 q11EdgeS005G030082P06LogH2 q11EdgeS005G030082P06LogH3_exact hBridge32
theorem q11EdgeS005G030082P06LogH1_exact : hsum (q11EdgeS005G030082P06LogY ^ 2) 1 5 = q11EdgeS005G030082P06LogH1 := by
  have hBridge1 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge8 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogH1 = N3.frac (54332226139916361376406810629646784121909818047982847819395668346002305131582989145350852070597685409) (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875) := by simp only [q11EdgeS005G030082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P06LogH2 = N3.frac (5139916388316674635189895047798321259795172310247436959479880319568726224416) (25400205115719652058431995852689857939751359571426965002829781358910599046875) := by simp only [q11EdgeS005G030082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25400205115719652058431995852689857939751359571426965002829781358910599046875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103522648017560373827449 : Int) * (5139916388316674635189895047798321259795172310247436959479880319568726224416 : Int) * (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 : Int) = (532097755107397274009964242499986379852126992674598466721898161649224805830240095750449612834794784 : Int) * 6354294558611244944988025 * 25400205115719652058431995852689857939751359571426965002829781358910599046875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH2) = N3.frac (532097755107397274009964242499986379852126992674598466721898161649224805830240095750449612834794784) (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 + (532097755107397274009964242499986379852126992674598466721898161649224805830240095750449612834794784 : Int) * 3) * (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 : Int) = (54332226139916361376406810629646784121909818047982847819395668346002305131582989145350852070597685409 : Int) * 3 * 161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH2)) = N3.frac (54332226139916361376406810629646784121909818047982847819395668346002305131582989145350852070597685409) (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54332226139916361376406810629646784121909818047982847819395668346002305131582989145350852070597685409 : Int) * 161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 = (54332226139916361376406810629646784121909818047982847819395668346002305131582989145350852070597685409 : Int) * 161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH2)) = q11EdgeS005G030082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 1 4 q11EdgeS005G030082P06LogH2 q11EdgeS005G030082P06LogH1 q11EdgeS005G030082P06LogH2_exact hBridge32
theorem q11EdgeS005G030082P06LogH0_exact : hsum (q11EdgeS005G030082P06LogY ^ 2) 0 6 = q11EdgeS005G030082P06LogH0 := by
  have hBridge1 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge8 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P06LogH0 = N3.frac (1031210205067227015371301605388667648993255855173870932798528840931238571970617171139543257198555495865342268416744971780288516) (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875) := by simp only [q11EdgeS005G030082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P06LogH1 = N3.frac (54332226139916361376406810629646784121909818047982847819395668346002305131582989145350852070597685409) (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875) := by simp only [q11EdgeS005G030082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (103522648017560373827449 : Int) * (54332226139916361376406810629646784121909818047982847819395668346002305131582989145350852070597685409 : Int) * (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 : Int) = (5624615922693054430104985443435732695927860617647191217019733086204122857376679382283649844075080299769577915682681750991641 : Int) * 6354294558611244944988025 * 161400385154426892307190539161440393226173073165924748058021310553059240977258247148801207373288671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH1) = N3.frac (5624615922693054430104985443435732695927860617647191217019733086204122857376679382283649844075080299769577915682681750991641) (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 + (5624615922693054430104985443435732695927860617647191217019733086204122857376679382283649844075080299769577915682681750991641 : Int) * 1) * (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 : Int) = (1031210205067227015371301605388667648993255855173870932798528840931238571970617171139543257198555495865342268416744971780288516 : Int) * 1 * 1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH1)) = N3.frac (1031210205067227015371301605388667648993255855173870932798528840931238571970617171139543257198555495865342268416744971780288516) (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1031210205067227015371301605388667648993255855173870932798528840931238571970617171139543257198555495865342268416744971780288516 : Int) * 1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 = (1031210205067227015371301605388667648993255855173870932798528840931238571970617171139543257198555495865342268416744971780288516 : Int) * 1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P06LogY ^ 2) * q11EdgeS005G030082P06LogH1)) = q11EdgeS005G030082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 0 5 q11EdgeS005G030082P06LogH1 q11EdgeS005G030082P06LogH0 q11EdgeS005G030082P06LogH1_exact hBridge32
theorem q11EdgeS005G030082P06LogP0_exact : (q11EdgeS005G030082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P06LogP0 := by
  have hBridge1 : q11EdgeS005G030082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P06LogP1_exact : (q11EdgeS005G030082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P06LogP1 := by
  have hBridge1 : q11EdgeS005G030082P06LogP1 = N3.frac (103522648017560373827449) (6354294558611244944988025) := by simp only [q11EdgeS005G030082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge10 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (103522648017560373827449 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 1 * 6354294558611244944988025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P06LogP0 * (q11EdgeS005G030082P06LogY ^ 2)) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (103522648017560373827449 : Int) * 6354294558611244944988025 = (103522648017560373827449 : Int) * 6354294558611244944988025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P06LogP0 * (q11EdgeS005G030082P06LogY ^ 2)) = q11EdgeS005G030082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 0 q11EdgeS005G030082P06LogP0 q11EdgeS005G030082P06LogP1 q11EdgeS005G030082P06LogP0_exact hBridge19
theorem q11EdgeS005G030082P06LogP2_exact : (q11EdgeS005G030082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P06LogP2 := by
  have hBridge1 : q11EdgeS005G030082P06LogP2 = N3.frac (10716938652567696797283197858863755841625847601) (40377059337596476219458453648109313708567393400625) := by simp only [q11EdgeS005G030082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P06LogP1 = N3.frac (103522648017560373827449) (6354294558611244944988025) := by simp only [q11EdgeS005G030082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge10 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge9.trans hBridge8
  have hInt11 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40377059337596476219458453648109313708567393400625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103522648017560373827449 : Int) * (103522648017560373827449 : Int) * (40377059337596476219458453648109313708567393400625 : Int) = (10716938652567696797283197858863755841625847601 : Int) * 6354294558611244944988025 * 6354294558611244944988025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P06LogP1 * (q11EdgeS005G030082P06LogY ^ 2)) = N3.frac (10716938652567696797283197858863755841625847601) (40377059337596476219458453648109313708567393400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40377059337596476219458453648109313708567393400625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40377059337596476219458453648109313708567393400625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10716938652567696797283197858863755841625847601 : Int) * 40377059337596476219458453648109313708567393400625 = (10716938652567696797283197858863755841625847601 : Int) * 40377059337596476219458453648109313708567393400625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P06LogP1 * (q11EdgeS005G030082P06LogY ^ 2)) = q11EdgeS005G030082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 1 q11EdgeS005G030082P06LogP1 q11EdgeS005G030082P06LogP2 q11EdgeS005G030082P06LogP1_exact hBridge19
theorem q11EdgeS005G030082P06LogP3_exact : (q11EdgeS005G030082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P06LogP3 := by
  have hBridge1 : q11EdgeS005G030082P06LogP3 = N3.frac (1109445867955553420740802182897192764200210062778802165712181144599849) (256567728441612647054868644976665231714660197691181464675048296554652515625) := by simp only [q11EdgeS005G030082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P06LogP2 = N3.frac (10716938652567696797283197858863755841625847601) (40377059337596476219458453648109313708567393400625) := by simp only [q11EdgeS005G030082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge10 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge9.trans hBridge8
  have hInt11 : (40377059337596476219458453648109313708567393400625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (256567728441612647054868644976665231714660197691181464675048296554652515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10716938652567696797283197858863755841625847601 : Int) * (103522648017560373827449 : Int) * (256567728441612647054868644976665231714660197691181464675048296554652515625 : Int) = (1109445867955553420740802182897192764200210062778802165712181144599849 : Int) * 40377059337596476219458453648109313708567393400625 * 6354294558611244944988025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P06LogP2 * (q11EdgeS005G030082P06LogY ^ 2)) = N3.frac (1109445867955553420740802182897192764200210062778802165712181144599849) (256567728441612647054868644976665231714660197691181464675048296554652515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256567728441612647054868644976665231714660197691181464675048296554652515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (256567728441612647054868644976665231714660197691181464675048296554652515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1109445867955553420740802182897192764200210062778802165712181144599849 : Int) * 256567728441612647054868644976665231714660197691181464675048296554652515625 = (1109445867955553420740802182897192764200210062778802165712181144599849 : Int) * 256567728441612647054868644976665231714660197691181464675048296554652515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P06LogP2 * (q11EdgeS005G030082P06LogY ^ 2)) = q11EdgeS005G030082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 2 q11EdgeS005G030082P06LogP2 q11EdgeS005G030082P06LogP3 q11EdgeS005G030082P06LogP2_exact hBridge19
theorem q11EdgeS005G030082P06LogP4_exact : (q11EdgeS005G030082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P06LogP4 := by
  have hBridge1 : q11EdgeS005G030082P06LogP4 = N3.frac (114852774082899520603164103101286851805890298883463829388108596704018053639270860101677455201) (1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625) := by simp only [q11EdgeS005G030082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P06LogP3 = N3.frac (1109445867955553420740802182897192764200210062778802165712181144599849) (256567728441612647054868644976665231714660197691181464675048296554652515625) := by simp only [q11EdgeS005G030082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge10 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge9.trans hBridge8
  have hInt11 : (256567728441612647054868644976665231714660197691181464675048296554652515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1109445867955553420740802182897192764200210062778802165712181144599849 : Int) * (103522648017560373827449 : Int) * (1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625 : Int) = (114852774082899520603164103101286851805890298883463829388108596704018053639270860101677455201 : Int) * 256567728441612647054868644976665231714660197691181464675048296554652515625 * 6354294558611244944988025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P06LogP3 * (q11EdgeS005G030082P06LogY ^ 2)) = N3.frac (114852774082899520603164103101286851805890298883463829388108596704018053639270860101677455201) (1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (114852774082899520603164103101286851805890298883463829388108596704018053639270860101677455201 : Int) * 1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625 = (114852774082899520603164103101286851805890298883463829388108596704018053639270860101677455201 : Int) * 1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P06LogP3 * (q11EdgeS005G030082P06LogY ^ 2)) = q11EdgeS005G030082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 3 q11EdgeS005G030082P06LogP3 q11EdgeS005G030082P06LogP4 q11EdgeS005G030082P06LogP3_exact hBridge19
theorem q11EdgeS005G030082P06LogP5_exact : (q11EdgeS005G030082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P06LogP5 := by
  have hBridge1 : q11EdgeS005G030082P06LogP5 = N3.frac (11889863305224387538785366697024099160765933582691480515884451939250832038533554081745837621486200207293258601612249) (10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625) := by simp only [q11EdgeS005G030082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P06LogP4 = N3.frac (114852774082899520603164103101286851805890298883463829388108596704018053639270860101677455201) (1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625) := by simp only [q11EdgeS005G030082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge10 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge9.trans hBridge8
  have hInt11 : (1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (114852774082899520603164103101286851805890298883463829388108596704018053639270860101677455201 : Int) * (103522648017560373827449 : Int) * (10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625 : Int) = (11889863305224387538785366697024099160765933582691480515884451939250832038533554081745837621486200207293258601612249 : Int) * 1630306920751786790981722617792327204304778516827522707656780914677366070477356031806072801750390625 * 6354294558611244944988025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P06LogP4 * (q11EdgeS005G030082P06LogY ^ 2)) = N3.frac (11889863305224387538785366697024099160765933582691480515884451939250832038533554081745837621486200207293258601612249) (10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11889863305224387538785366697024099160765933582691480515884451939250832038533554081745837621486200207293258601612249 : Int) * 10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625 = (11889863305224387538785366697024099160765933582691480515884451939250832038533554081745837621486200207293258601612249 : Int) * 10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P06LogP4 * (q11EdgeS005G030082P06LogY ^ 2)) = q11EdgeS005G030082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 4 q11EdgeS005G030082P06LogP4 q11EdgeS005G030082P06LogP5 q11EdgeS005G030082P06LogP4_exact hBridge19
theorem q11EdgeS005G030082P06LogP6_exact : (q11EdgeS005G030082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P06LogP6 := by
  have hBridge1 : q11EdgeS005G030082P06LogP6 = N3.frac (1230870133923651276590272460049185715659001212010279615926664245625627531174123379231698875697953332134389127041558902469721030454330822801) (65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625) := by simp only [q11EdgeS005G030082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P06LogP5 = N3.frac (11889863305224387538785366697024099160765933582691480515884451939250832038533554081745837621486200207293258601612249) (10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625) := by simp only [q11EdgeS005G030082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge10 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge9.trans hBridge8
  have hInt11 : (10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11889863305224387538785366697024099160765933582691480515884451939250832038533554081745837621486200207293258601612249 : Int) * (103522648017560373827449 : Int) * (65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625 : Int) = (1230870133923651276590272460049185715659001212010279615926664245625627531174123379231698875697953332134389127041558902469721030454330822801 : Int) * 10359450395399332938799965858032645619164929237941653955368778867121560092052934260174339468227074904702754449505679697265625 * 6354294558611244944988025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P06LogP5 * (q11EdgeS005G030082P06LogY ^ 2)) = N3.frac (1230870133923651276590272460049185715659001212010279615926664245625627531174123379231698875697953332134389127041558902469721030454330822801) (65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1230870133923651276590272460049185715659001212010279615926664245625627531174123379231698875697953332134389127041558902469721030454330822801 : Int) * 65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625 = (1230870133923651276590272460049185715659001212010279615926664245625627531174123379231698875697953332134389127041558902469721030454330822801 : Int) * 65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P06LogP5 * (q11EdgeS005G030082P06LogY ^ 2)) = q11EdgeS005G030082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06LogY ^ 2) 5 q11EdgeS005G030082P06LogP5 q11EdgeS005G030082P06LogP6 q11EdgeS005G030082P06LogP5_exact hBridge19
def q11EdgeS005G030082P06LogPositive : QI := ⟨((282220871933 : Rat) / 1099511627776), ((141110435973 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082P06LogPositive_exact : logPos q11EdgeS005G030082P06LogArgument q11EdgeS005G030082P06LogK = q11EdgeS005G030082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P06LogArgument q11EdgeS005G030082P06LogK q11EdgeS005G030082P06LogDown q11EdgeS005G030082P06LogUp q11EdgeS005G030082P06LogY q11EdgeS005G030082P06LogH0 q11EdgeS005G030082P06LogP6 q11EdgeS005G030082P06LogPositive
    q11EdgeS005G030082P06LogDown_exact q11EdgeS005G030082P06LogUp_exact q11EdgeS005G030082P06LogY_exact q11EdgeS005G030082P06LogH0_exact q11EdgeS005G030082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P06LogDown = N3.frac (1421260983669) (1099511627776) := by simp only [q11EdgeS005G030082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P06LogUp = N3.frac (710630491835) (549755813888) := by simp only [q11EdgeS005G030082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P06LogY = N3.frac (321749355893) (2520772611445) := by simp only [q11EdgeS005G030082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P06LogH0 = N3.frac (1031210205067227015371301605388667648993255855173870932798528840931238571970617171139543257198555495865342268416744971780288516) (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875) := by simp only [q11EdgeS005G030082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P06LogP6 = N3.frac (1230870133923651276590272460049185715659001212010279615926664245625627531174123379231698875697953332134389127041558902469721030454330822801) (65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625) := by simp only [q11EdgeS005G030082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1421260983669 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2520772611445 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2520772611445 ≤ (321749355893 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G030082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (321749355893 : Int) * (1031210205067227015371301605388667648993255855173870932798528840931238571970617171139543257198555495865342268416744971780288516 : Int) * (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 : Int) = (331791219270668736959325101770840673985026681303143864151441742507609864834263198535833791825846466404689099525075211565954291536704824788 : Int) * 2520772611445 * 1025585589144533960941196619945231916297327994556223741581509107845034449113240491757259607354480415565572690501062290029296875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0) = N3.frac (331791219270668736959325101770840673985026681303143864151441742507609864834263198535833791825846466404689099525075211565954291536704824788) (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (331791219270668736959325101770840673985026681303143864151441742507609864834263198535833791825846466404689099525075211565954291536704824788 : Int) * (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 : Int) = (663582438541337473918650203541681347970053362606287728302883485015219729668526397071667583651692932809378199050150423131908583073409649576 : Int) * 1 * 2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) = N3.frac (663582438541337473918650203541681347970053362606287728302883485015219729668526397071667583651692932809378199050150423131908583073409649576) (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (165934896872808459191585616452787819306782261757267864944890240027971964386503609311319607846745368486000888105766659849040034948439585230447459525090294189453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (321749355893 : Int) * (1230870133923651276590272460049185715659001212010279615926664245625627531174123379231698875697953332134389127041558902469721030454330822801 : Int) * (165934896872808459191585616452787819306782261757267864944890240027971964386503609311319607846745368486000888105766659849040034948439585230447459525090294189453125 : Int) = (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293 : Int) * 2520772611445 * 65826999277689091216888809199011207129155163049648756036804044595990004804637278397204871471046461906113281138608122453278837397178663089140869140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) = N3.frac (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293) (165934896872808459191585616452787819306782261757267864944890240027971964386503609311319607846745368486000888105766659849040034948439585230447459525090294189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2520772611445 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (321749355893 : Int) * (321749355893 : Int) * (6354294558611244944988025 : Int) = (103522648017560373827449 : Int) * 2520772611445 * 2520772611445 := by decide +kernel
  have hBridge36 : (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) = N3.frac (103522648017560373827449) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G030082P06LogY ^ 2) = (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogY) := pow_two q11EdgeS005G030082P06LogY
  have hBridge38 : (q11EdgeS005G030082P06LogY ^ 2) = N3.frac (103522648017560373827449) (6354294558611244944988025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6354294558611244944988025 - (103522648017560373827449 : Int) * 1) * (6354294558611244944988025 : Int) = (6250771910593684571160576 : Int) * 1 * 6354294558611244944988025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2)) = N3.frac (6250771910593684571160576) (6354294558611244944988025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (165934896872808459191585616452787819306782261757267864944890240027971964386503609311319607846745368486000888105766659849040034948439585230447459525090294189453125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6354294558611244944988025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (163231525198054330262550009670105386253015305351644673547808855217873814076456946583290770420138775018197834281046896986831302884425628464576585321676800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6250771910593684571160576 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293 : Int) * 6354294558611244944988025 * (163231525198054330262550009670105386253015305351644673547808855217873814076456946583290770420138775018197834281046896986831302884425628464576585321676800000000000 : Int) = (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293 : Int) * 165934896872808459191585616452787819306782261757267864944890240027971964386503609311319607846745368486000888105766659849040034948439585230447459525090294189453125 * (6250771910593684571160576 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))) = N3.frac (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293) (163231525198054330262550009670105386253015305351644673547808855217873814076456946583290770420138775018197834281046896986831302884425628464576585321676800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (163231525198054330262550009670105386253015305351644673547808855217873814076456946583290770420138775018197834281046896986831302884425628464576585321676800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293 : Int) * (81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000 : Int) = (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293 : Int) * 1 * 163231525198054330262550009670105386253015305351644673547808855217873814076456946583290770420138775018197834281046896986831302884425628464576585321676800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2)))) = N3.frac (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293) (81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G030082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G030082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G030082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G030082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((710630491835 : Int) * 1099511627776 - (1421260983669 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G030082P06LogUp - q11EdgeS005G030082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1421260983669 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1421260983669 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1421260983669 : Int) = (1 : Int) * 1099511627776 * (1421260983669 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G030082P06LogUp - q11EdgeS005G030082P06LogDown) / q11EdgeS005G030082P06LogDown) = N3.frac (1) (1421260983669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((663582438541337473918650203541681347970053362606287728302883485015219729668526397071667583651692932809378199050150423131908583073409649576 : Int) * 81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000 - (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293 : Int) * 2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375) * (2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 : Int) = (691317077853173006674357029418797581551892002548063409996769664658393790172318740447663831199625069136926467294088896156523455674159506531790225098741523849881627 : Int) * 2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 * 81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) = N3.frac (691317077853173006674357029418797581551892002548063409996769664658393790172318740447663831199625069136926467294088896156523455674159506531790225098741523849881627) (2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G030082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((691317077853173006674357029418797581551892002548063409996769664658393790172318740447663831199625069136926467294088896156523455674159506531790225098741523849881627 : Int) * 1 + (0 : Int) * 2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000) * (2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 : Int) = (691317077853173006674357029418797581551892002548063409996769664658393790172318740447663831199625069136926467294088896156523455674159506531790225098741523849881627 : Int) * 2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) + ((q11EdgeS005G030082P06LogK : Rat) * L2.lo)) = N3.frac (691317077853173006674357029418797581551892002548063409996769664658393790172318740447663831199625069136926467294088896156523455674159506531790225098741523849881627) (2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((663582438541337473918650203541681347970053362606287728302883485015219729668526397071667583651692932809378199050150423131908583073409649576 : Int) * 81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000 + (396031672777865447081667353290202079112419883992013802119231645354118400969201975296711686463948755432612800540644125512252748484077179388558468116293 : Int) * 2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375) * (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Int) = (138263415575862219415539229785237525373809067953896624468048515119652615753138110982326232313841608088709417030528268198441193591593637586347863787677276549111393 : Int) * 2585268063808225716269229833742549430520977143913196864944129548106579624667170198933263297467768924966337497671337534383762669150927734375 * 81615762599027165131275004835052693126507652675822336773904427608936907038228473291645385210069387509098917140523448493415651442212814232288292660838400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) = N3.frac (138263415575862219415539229785237525373809067953896624468048515119652615753138110982326232313841608088709417030528268198441193591593637586347863787677276549111393) (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1421260983669 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((138263415575862219415539229785237525373809067953896624468048515119652615753138110982326232313841608088709417030528268198441193591593637586347863787677276549111393 : Int) * 1421260983669 + (1 : Int) * 538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000) * (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Int) = (138263415576241223721815908464010005963190418937158525987410927185708970407902655603906706370862508097641468218472903844850473450512226554537437000083036549111393 : Int) * 538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 * 1421260983669 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) + ((q11EdgeS005G030082P06LogUp - q11EdgeS005G030082P06LogDown) / q11EdgeS005G030082P06LogDown)) = N3.frac (138263415576241223721815908464010005963190418937158525987410927185708970407902655603906706370862508097641468218472903844850473450512226554537437000083036549111393) (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G030082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((138263415576241223721815908464010005963190418937158525987410927185708970407902655603906706370862508097641468218472903844850473450512226554537437000083036549111393 : Int) * 1 + (0 : Int) * 538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000) * (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Int) = (138263415576241223721815908464010005963190418937158525987410927185708970407902655603906706370862508097641468218472903844850473450512226554537437000083036549111393 : Int) * 538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) + ((q11EdgeS005G030082P06LogUp - q11EdgeS005G030082P06LogDown) / q11EdgeS005G030082P06LogDown)) + ((q11EdgeS005G030082P06LogK : Rat) * L2.hi)) = N3.frac (138263415576241223721815908464010005963190418937158525987410927185708970407902655603906706370862508097641468218472903844850473450512226554537437000083036549111393) (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 : Nat) := by decide +kernel
  have hInt113 : (282220871933 : Int) * 2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 ≤ (691317077853173006674357029418797581551892002548063409996769664658393790172318740447663831199625069136926467294088896156523455674159506531790225098741523849881627 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (691317077853173006674357029418797581551892002548063409996769664658393790172318740447663831199625069136926467294088896156523455674159506531790225098741523849881627 : Int) * 1099511627776 < ((282220871933 : Int)+1) * 2693320165767896449332075159556738873174752538302137113538846111094917932261539618624297711932289787800264265637273800282716497593022869665513657807667200000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) + ((q11EdgeS005G030082P06LogK : Rat) * L2.lo))) = N3.frac (282220871933) 1099511627776 := root129_rdn_cert (282220871933 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 : Nat) := by decide +kernel
  have hInt117 : ((282220871946 : Int)-1) * 538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 < (138263415576241223721815908464010005963190418937158525987410927185708970407902655603906706370862508097641468218472903844850473450512226554537437000083036549111393 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (138263415576241223721815908464010005963190418937158525987410927185708970407902655603906706370862508097641468218472903844850473450512226554537437000083036549111393 : Int) * 1099511627776 ≤ (282220871946 : Int) * 538664033153579289866415031911347774634950507660427422707769222218983586452307923724859542386457957560052853127454760056543299518604573933102731561533440000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) + ((q11EdgeS005G030082P06LogUp - q11EdgeS005G030082P06LogDown) / q11EdgeS005G030082P06LogDown)) + ((q11EdgeS005G030082P06LogK : Rat) * L2.hi))) = N3.frac (282220871946) 1099511627776 := root129_rup_cert (282220871946 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G030082P06LogPositive.lo = N3.frac (282220871933) (1099511627776) := by simp only [q11EdgeS005G030082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G030082P06LogPositive.hi = N3.frac (141110435973) (549755813888) := by simp only [q11EdgeS005G030082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (282220871933 : Int) * 1099511627776 = (282220871933 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) + ((q11EdgeS005G030082P06LogK : Rat) * L2.lo))) = q11EdgeS005G030082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (282220871946 : Int) * 549755813888 = (141110435973 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P06LogY * q11EdgeS005G030082P06LogP6) / ((1 : Rat) - (q11EdgeS005G030082P06LogY ^ 2))))) + ((q11EdgeS005G030082P06LogUp - q11EdgeS005G030082P06LogDown) / q11EdgeS005G030082P06LogDown)) + ((q11EdgeS005G030082P06LogK : Rat) * L2.hi))) = q11EdgeS005G030082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G030082P06LogValue : QI := ⟨((282220871933 : Rat) / 1099511627776), ((141110435973 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082P06LogValue_exact : logI q11EdgeS005G030082P06LogArgument = q11EdgeS005G030082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P06LogArgument q11EdgeS005G030082P06LogK q11EdgeS005G030082P06LogPositive q11EdgeS005G030082P06LogValue q11EdgeS005G030082P06LogK_exact q11EdgeS005G030082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P06LogArgument = N3.frac (708613105525878115377986809668737000096089521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (708613105525878115377986809668737000096089521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P06LogPositive.lo = N3.frac (282220871933) (1099511627776) := by simp only [q11EdgeS005G030082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P06LogPositive.hi = N3.frac (141110435973) (549755813888) := by simp only [q11EdgeS005G030082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P06LogValue.lo = N3.frac (282220871933) (1099511627776) := by simp only [q11EdgeS005G030082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P06LogValue.hi = N3.frac (141110435973) (549755813888) := by simp only [q11EdgeS005G030082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (282220871933 : Int) * 1099511627776 = (282220871933 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P06LogPositive.lo = q11EdgeS005G030082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (141110435973 : Int) * 549755813888 = (141110435973 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P06LogPositive.hi = q11EdgeS005G030082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P06AtanMagnitude : Rat := ((27001746310755440041 : Rat) / 13712651675000000000)
def q11EdgeS005G030082P06AtanReduced : Rat := ((13712651675000000000 : Rat) / 27001746310755440041)
def q11EdgeS005G030082P06AtanRatio : Rat := ((423557039244559959 : Rat) / 67716144296510880082)
def q11EdgeS005G030082P06AtanDown : Rat := ((6877324373 : Rat) / 1099511627776)
def q11EdgeS005G030082P06AtanUp : Rat := ((3438662187 : Rat) / 549755813888)
def q11EdgeS005G030082P06AtanIndex : Nat := 2
theorem q11EdgeS005G030082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P06AtanArgument = q11EdgeS005G030082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P06AtanArgument = N3.frac (-27001746310755440041) (13712651675000000000) := by simp only [q11EdgeS005G030082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (13712651675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-27001746310755440041 : Int) * 1 < (0 : Int) * 13712651675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P06AtanArgument) = N3.frac (27001746310755440041) (13712651675000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-27001746310755440041) (13712651675000000000))
  have hBridge8 : q11EdgeS005G030082P06AtanMagnitude = N3.frac (27001746310755440041) (13712651675000000000) := by simp only [q11EdgeS005G030082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13712651675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13712651675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (27001746310755440041 : Int) * 13712651675000000000 = (27001746310755440041 : Int) * 13712651675000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P06AtanArgument) = q11EdgeS005G030082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P06AtanMagnitude = q11EdgeS005G030082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P06AtanMagnitude = N3.frac (27001746310755440041) (13712651675000000000) := by simp only [q11EdgeS005G030082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (13712651675000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 13712651675000000000 < (27001746310755440041 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (13712651675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 13712651675000000000 * (27001746310755440041 : Int) = (13712651675000000000 : Int) * 1 * (27001746310755440041 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082P06AtanMagnitude) = N3.frac (13712651675000000000) (27001746310755440041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082P06AtanReduced = N3.frac (13712651675000000000) (27001746310755440041) := by simp only [q11EdgeS005G030082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (13712651675000000000 : Int) * 27001746310755440041 = (13712651675000000000 : Int) * 27001746310755440041 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082P06AtanMagnitude) = q11EdgeS005G030082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082P06AtanIndex_exact : atIdx q11EdgeS005G030082P06AtanReduced = q11EdgeS005G030082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P06AtanReduced = N3.frac (13712651675000000000) (27001746310755440041) := by simp only [q11EdgeS005G030082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (27001746310755440041 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 27001746310755440041 ≤ (13712651675000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (27001746310755440041 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 27001746310755440041 ≤ (13712651675000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (27001746310755440041 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (13712651675000000000 : Int) * 8 < (5 : Int) * 27001746310755440041 := by decide +kernel
  have hBridge37 : q11EdgeS005G030082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G030082P06AtanIndex]
theorem q11EdgeS005G030082P06AtanRatio_exact : (q11EdgeS005G030082P06AtanReduced - (q11EdgeS005G030082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P06AtanReduced * ((q11EdgeS005G030082P06AtanIndex : Rat) / 4)) = q11EdgeS005G030082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P06AtanReduced = N3.frac (13712651675000000000) (27001746310755440041) := by simp only [q11EdgeS005G030082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G030082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G030082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (54003492621510880082 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((13712651675000000000 : Int) * 2 - (1 : Int) * 27001746310755440041) * (54003492621510880082 : Int) = (423557039244559959 : Int) * 27001746310755440041 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P06AtanReduced - ((q11EdgeS005G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (423557039244559959) (54003492621510880082) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13712651675000000000 : Int) * (1 : Int) * (27001746310755440041 : Int) = (6856325837500000000 : Int) * 27001746310755440041 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P06AtanReduced * ((q11EdgeS005G030082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (6856325837500000000) (27001746310755440041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 27001746310755440041 + (6856325837500000000 : Int) * 1) * (27001746310755440041 : Int) = (33858072148255440041 : Int) * 1 * 27001746310755440041 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P06AtanReduced * ((q11EdgeS005G030082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33858072148255440041) (27001746310755440041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (54003492621510880082 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (27001746310755440041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (67716144296510880082 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33858072148255440041 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (423557039244559959 : Int) * 27001746310755440041 * (67716144296510880082 : Int) = (423557039244559959 : Int) * 54003492621510880082 * (33858072148255440041 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P06AtanReduced - ((q11EdgeS005G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P06AtanReduced * ((q11EdgeS005G030082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (423557039244559959) (67716144296510880082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P06AtanRatio = N3.frac (423557039244559959) (67716144296510880082) := by simp only [q11EdgeS005G030082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (67716144296510880082 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (67716144296510880082 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (423557039244559959 : Int) * 67716144296510880082 = (423557039244559959 : Int) * 67716144296510880082 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P06AtanReduced - ((q11EdgeS005G030082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P06AtanReduced * ((q11EdgeS005G030082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P06AtanDown_exact : rdn q11EdgeS005G030082P06AtanRatio = q11EdgeS005G030082P06AtanDown := by
  have hBridge1 : q11EdgeS005G030082P06AtanRatio = N3.frac (423557039244559959) (67716144296510880082) := by simp only [q11EdgeS005G030082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (67716144296510880082 : Nat) := by decide +kernel
  have hInt3 : (6877324373 : Int) * 67716144296510880082 ≤ (423557039244559959 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (423557039244559959 : Int) * 1099511627776 < ((6877324373 : Int)+1) * 67716144296510880082 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P06AtanRatio) = N3.frac (6877324373) 1099511627776 := root129_rdn_cert (6877324373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6877324373 : Int) * 1099511627776 = (6877324373 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P06AtanRatio) = q11EdgeS005G030082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P06AtanUp_exact : rup q11EdgeS005G030082P06AtanRatio = q11EdgeS005G030082P06AtanUp := by
  have hBridge1 : q11EdgeS005G030082P06AtanRatio = N3.frac (423557039244559959) (67716144296510880082) := by simp only [q11EdgeS005G030082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (67716144296510880082 : Nat) := by decide +kernel
  have hInt3 : ((6877324374 : Int)-1) * 67716144296510880082 < (423557039244559959 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (423557039244559959 : Int) * 1099511627776 ≤ (6877324374 : Int) * 67716144296510880082 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P06AtanRatio) = N3.frac (6877324374) 1099511627776 := root129_rup_cert (6877324374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P06AtanUp = N3.frac (3438662187) (549755813888) := by simp only [q11EdgeS005G030082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6877324374 : Int) * 549755813888 = (3438662187 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P06AtanRatio) = q11EdgeS005G030082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P06AtanH0 : Rat := ((8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G030082P06AtanH1 : Rat := ((2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G030082P06AtanH2 : Rat := ((1224390799807125468274793123427041678791443151059211137666228915827055614413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G030082P06AtanH3 : Rat := ((144684259432257573066741226684023173694683183142799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G030082P06AtanH4 : Rat := ((13297758337446137783179775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G030082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P06AtanP1 : Rat := ((47297590531459843129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G030082P06AtanP2 : Rat := ((2237062070081639806009083078701288510641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G030082P06AtanP3 : Rat := ((105807645784181322907721443257020561003723808105435907235689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G030082P06AtanP4 : Rat := ((5004446705397951526856820719608155492129739327976214152269117641153071970230881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G030082P06AtanP5 : Rat := ((236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G030082P06AtanP6 : Rat := ((11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G030082P06AtanH6_exact : hsum (-q11EdgeS005G030082P06AtanDown ^ 2) 6 0 = q11EdgeS005G030082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge8 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (-47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P06AtanH5_exact : hsum (-q11EdgeS005G030082P06AtanDown ^ 2) 5 1 = q11EdgeS005G030082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge8 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (-47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-47297590531459843129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH6)) = q11EdgeS005G030082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P06AtanDown ^ 2) 5 0 q11EdgeS005G030082P06AtanH6 q11EdgeS005G030082P06AtanH5 q11EdgeS005G030082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2a777312e99c5725 : q11EdgeS005G030082P06AtanH4 = N3.frac (13297758337446137783179775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanH4_exact : hsum (-q11EdgeS005G030082P06AtanDown ^ 2) 4 2 = q11EdgeS005G030082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge8 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (-47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P06AtanH4 = N3.frac (13297758337446137783179775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a777312e99c5725
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-47297590531459843129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-47297590531459843129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH5) = N3.frac (-47297590531459843129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-47297590531459843129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297758337446137783179775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH5)) = N3.frac (13297758337446137783179775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297758337446137783179775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297758337446137783179775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH5)) = q11EdgeS005G030082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P06AtanDown ^ 2) 4 1 q11EdgeS005G030082P06AtanH5 q11EdgeS005G030082P06AtanH4 q11EdgeS005G030082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cc4028930af31914 : q11EdgeS005G030082P06AtanH3 = N3.frac (144684259432257573066741226684023173694683183142799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanH3_exact : hsum (-q11EdgeS005G030082P06AtanDown ^ 2) 3 3 = q11EdgeS005G030082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge8 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (-47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P06AtanH3 = N3.frac (144684259432257573066741226684023173694683183142799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc4028930af31914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P06AtanH4 = N3.frac (13297758337446137783179775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2a777312e99c5725
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-47297590531459843129 : Int) * (13297758337446137783179775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-628951928830833631938822126977893036305515975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH4) = N3.frac (-628951928830833631938822126977893036305515975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-628951928830833631938822126977893036305515975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684259432257573066741226684023173694683183142799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH4)) = N3.frac (144684259432257573066741226684023173694683183142799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684259432257573066741226684023173694683183142799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684259432257573066741226684023173694683183142799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH4)) = q11EdgeS005G030082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P06AtanDown ^ 2) 3 2 q11EdgeS005G030082P06AtanH4 q11EdgeS005G030082P06AtanH3 q11EdgeS005G030082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_17ba2affd17b599c : q11EdgeS005G030082P06AtanH2 = N3.frac (1224390799807125468274793123427041678791443151059211137666228915827055614413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanH2_exact : hsum (-q11EdgeS005G030082P06AtanDown ^ 2) 2 4 = q11EdgeS005G030082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge8 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (-47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P06AtanH2 = N3.frac (1224390799807125468274793123427041678791443151059211137666228915827055614413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_17ba2affd17b599c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P06AtanH3 = N3.frac (144684259432257573066741226684023173694683183142799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cc4028930af31914
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-47297590531459843129 : Int) * (144684259432257573066741226684023173694683183142799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-6843216858974425286408917560170535400637895118560062408836333745978071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH3) = N3.frac (-6843216858974425286408917560170535400637895118560062408836333745978071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-6843216858974425286408917560170535400637895118560062408836333745978071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224390799807125468274793123427041678791443151059211137666228915827055614413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH3)) = N3.frac (1224390799807125468274793123427041678791443151059211137666228915827055614413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224390799807125468274793123427041678791443151059211137666228915827055614413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224390799807125468274793123427041678791443151059211137666228915827055614413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH3)) = q11EdgeS005G030082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P06AtanDown ^ 2) 2 3 q11EdgeS005G030082P06AtanH3 q11EdgeS005G030082P06AtanH2 q11EdgeS005G030082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a0e7b6f2f6c2d5d7 : q11EdgeS005G030082P06AtanH1 = N3.frac (2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanH1_exact : hsum (-q11EdgeS005G030082P06AtanDown ^ 2) 1 5 = q11EdgeS005G030082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge8 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (-47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P06AtanH1 = N3.frac (2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a0e7b6f2f6c2d5d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P06AtanH2 = N3.frac (1224390799807125468274793123427041678791443151059211137666228915827055614413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_17ba2affd17b599c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-47297590531459843129 : Int) * (1224390799807125468274793123427041678791443151059211137666228915827055614413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-57910734699764041871104917312413831877852879154151817482220653521516230124154886799891691418277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH2) = N3.frac (-57910734699764041871104917312413831877852879154151817482220653521516230124154886799891691418277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-57910734699764041871104917312413831877852879154151817482220653521516230124154886799891691418277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH2)) = N3.frac (2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH2)) = q11EdgeS005G030082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P06AtanDown ^ 2) 1 4 q11EdgeS005G030082P06AtanH2 q11EdgeS005G030082P06AtanH1 q11EdgeS005G030082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f7902418e3277e09 : q11EdgeS005G030082P06AtanH0 = N3.frac (8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanH0_exact : hsum (-q11EdgeS005G030082P06AtanDown ^ 2) 0 6 = q11EdgeS005G030082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge8 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (-47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P06AtanH0 = N3.frac (8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f7902418e3277e09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P06AtanH1 = N3.frac (2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a0e7b6f2f6c2d5d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-47297590531459843129 : Int) * (2467007115753951381124378965708520278534245870442779797471350836381142267046515680389721318720327003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-116683492399128148041076360898960988393796019707921413680918797540126857053281424878016728793053344884954770037962712387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH1) = N3.frac (-116683492399128148041076360898960988393796019707921413680918797540126857053281424878016728793053344884954770037962712387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-116683492399128148041076360898960988393796019707921413680918797540126857053281424878016728793053344884954770037962712387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH1)) = N3.frac (8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P06AtanDown ^ 2)) * q11EdgeS005G030082P06AtanH1)) = q11EdgeS005G030082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P06AtanDown ^ 2) 0 5 q11EdgeS005G030082P06AtanH1 q11EdgeS005G030082P06AtanH0 q11EdgeS005G030082P06AtanH1_exact hBridge33
theorem q11EdgeS005G030082P06AtanP0_exact : (q11EdgeS005G030082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_50b1b9624eab5d09 : q11EdgeS005G030082P06AtanP1 = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanP1_exact : (q11EdgeS005G030082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P06AtanP1 = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50b1b9624eab5d09
  have hBridge2 : q11EdgeS005G030082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge10 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (47297590531459843129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P06AtanP0 * (q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47297590531459843129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (47297590531459843129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P06AtanP0 * (q11EdgeS005G030082P06AtanDown ^ 2)) = q11EdgeS005G030082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06AtanDown ^ 2) 0 q11EdgeS005G030082P06AtanP0 q11EdgeS005G030082P06AtanP1 q11EdgeS005G030082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1797895098e02de3 : q11EdgeS005G030082P06AtanP2 = N3.frac (2237062070081639806009083078701288510641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanP2_exact : (q11EdgeS005G030082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P06AtanP2 = N3.frac (2237062070081639806009083078701288510641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1797895098e02de3
  have hBridge2 : q11EdgeS005G030082P06AtanP1 = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_50b1b9624eab5d09
  have hBridge3 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge10 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47297590531459843129 : Int) * (47297590531459843129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2237062070081639806009083078701288510641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P06AtanP1 * (q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (2237062070081639806009083078701288510641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2237062070081639806009083078701288510641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2237062070081639806009083078701288510641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P06AtanP1 * (q11EdgeS005G030082P06AtanDown ^ 2)) = q11EdgeS005G030082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06AtanDown ^ 2) 1 q11EdgeS005G030082P06AtanP1 q11EdgeS005G030082P06AtanP2 q11EdgeS005G030082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95cacc56c68be473 : q11EdgeS005G030082P06AtanP3 = N3.frac (105807645784181322907721443257020561003723808105435907235689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanP3_exact : (q11EdgeS005G030082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P06AtanP3 = N3.frac (105807645784181322907721443257020561003723808105435907235689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95cacc56c68be473
  have hBridge2 : q11EdgeS005G030082P06AtanP2 = N3.frac (2237062070081639806009083078701288510641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1797895098e02de3
  have hBridge3 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge10 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2237062070081639806009083078701288510641 : Int) * (47297590531459843129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (105807645784181322907721443257020561003723808105435907235689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P06AtanP2 * (q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (105807645784181322907721443257020561003723808105435907235689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105807645784181322907721443257020561003723808105435907235689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (105807645784181322907721443257020561003723808105435907235689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P06AtanP2 * (q11EdgeS005G030082P06AtanDown ^ 2)) = q11EdgeS005G030082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06AtanDown ^ 2) 2 q11EdgeS005G030082P06AtanP2 q11EdgeS005G030082P06AtanP3 q11EdgeS005G030082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ce4a4b997536f05 : q11EdgeS005G030082P06AtanP4 = N3.frac (5004446705397951526856820719608155492129739327976214152269117641153071970230881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanP4_exact : (q11EdgeS005G030082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P06AtanP4 = N3.frac (5004446705397951526856820719608155492129739327976214152269117641153071970230881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ce4a4b997536f05
  have hBridge2 : q11EdgeS005G030082P06AtanP3 = N3.frac (105807645784181322907721443257020561003723808105435907235689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95cacc56c68be473
  have hBridge3 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge10 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105807645784181322907721443257020561003723808105435907235689 : Int) * (47297590531459843129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5004446705397951526856820719608155492129739327976214152269117641153071970230881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P06AtanP3 * (q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (5004446705397951526856820719608155492129739327976214152269117641153071970230881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5004446705397951526856820719608155492129739327976214152269117641153071970230881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5004446705397951526856820719608155492129739327976214152269117641153071970230881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P06AtanP3 * (q11EdgeS005G030082P06AtanDown ^ 2)) = q11EdgeS005G030082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06AtanDown ^ 2) 3 q11EdgeS005G030082P06AtanP3 q11EdgeS005G030082P06AtanP4 q11EdgeS005G030082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a8ed338558cfff4d : q11EdgeS005G030082P06AtanP5 = N3.frac (236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanP5_exact : (q11EdgeS005G030082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P06AtanP5 = N3.frac (236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8ed338558cfff4d
  have hBridge2 : q11EdgeS005G030082P06AtanP4 = N3.frac (5004446705397951526856820719608155492129739327976214152269117641153071970230881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ce4a4b997536f05
  have hBridge3 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge10 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5004446705397951526856820719608155492129739327976214152269117641153071970230881 : Int) * (47297590531459843129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P06AtanP4 * (q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P06AtanP4 * (q11EdgeS005G030082P06AtanDown ^ 2)) = q11EdgeS005G030082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06AtanDown ^ 2) 4 q11EdgeS005G030082P06AtanP4 q11EdgeS005G030082P06AtanP5 q11EdgeS005G030082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_652777a26bf0ad59 : q11EdgeS005G030082P06AtanP6 = N3.frac (11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanP6_exact : (q11EdgeS005G030082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P06AtanP6 = N3.frac (11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_652777a26bf0ad59
  have hBridge2 : q11EdgeS005G030082P06AtanP5 = N3.frac (236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a8ed338558cfff4d
  have hBridge3 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6877324373 : Int) * (6877324373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (47297590531459843129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P06AtanDown ^ 2) = (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanDown) := pow_two q11EdgeS005G030082P06AtanDown
  have hBridge10 : (q11EdgeS005G030082P06AtanDown ^ 2) = N3.frac (47297590531459843129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236698271108425559155384091080803469209627849737805564088122950261280106246930558852140974171466649 : Int) * (47297590531459843129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P06AtanP5 * (q11EdgeS005G030082P06AtanDown ^ 2)) = N3.frac (11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P06AtanP5 * (q11EdgeS005G030082P06AtanDown ^ 2)) = q11EdgeS005G030082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P06AtanDown ^ 2) 5 q11EdgeS005G030082P06AtanP5 q11EdgeS005G030082P06AtanP6 q11EdgeS005G030082P06AtanP5_exact hBridge19
def q11EdgeS005G030082P06AtanSeries : QI := ⟨((967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227 : Rat) / (45045 * 2 ^ 520)), ((967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G030082P06AtanShifted : QI := ⟨((6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G030082P06AtanPositive : QI := ⟨((3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151 : Rat) / (859165191650390625 * 2 ^ 520)), ((16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G030082P06AtanValue : QI := ⟨((-605222827103 : Rat) / 549755813888), ((-302611413551 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_22e0180ce577561c : q11EdgeS005G030082P06AtanSeries.lo = N3.frac (967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6ffad4387703aaf : q11EdgeS005G030082P06AtanSeries.hi = N3.frac (967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanSeries_exact : atser q11EdgeS005G030082P06AtanRatio = q11EdgeS005G030082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P06AtanRatio q11EdgeS005G030082P06AtanDown q11EdgeS005G030082P06AtanUp q11EdgeS005G030082P06AtanH0 q11EdgeS005G030082P06AtanP6 q11EdgeS005G030082P06AtanSeries
    q11EdgeS005G030082P06AtanDown_exact q11EdgeS005G030082P06AtanUp_exact q11EdgeS005G030082P06AtanH0_exact q11EdgeS005G030082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P06AtanDown = N3.frac (6877324373) (1099511627776) := by simp only [q11EdgeS005G030082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P06AtanUp = N3.frac (3438662187) (549755813888) := by simp only [q11EdgeS005G030082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P06AtanH0 = N3.frac (8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f7902418e3277e09
  have hBridge7 : q11EdgeS005G030082P06AtanP6 = N3.frac (11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_652777a26bf0ad59
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6877324373 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6877324373 : Int) * (8947379144078739135009718854629537183564036776133551550544553751615803883431301457966843132386884532580519536115532101835453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (61534028662044591284311277070821359958234725126771618781612000938395956179510140387985805300231986661452719590730002667816878952395969 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanH0) = N3.frac (61534028662044591284311277070821359958234725126771618781612000938395956179510140387985805300231986661452719590730002667816878952395969) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6877324373 : Int) * (11195257906390783674641463651357038138800661898908133708082492042025598418348355159781602163877763702036816025395304721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (76993420061642289028182240005871332917064349065893370038538589615201188292417393344826321918626084500752504594768116117495264933 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanP6) = N3.frac (76993420061642289028182240005871332917064349065893370038538589615201188292417393344826321918626084500752504594768116117495264933) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (76993420061642289028182240005871332917064349065893370038538589615201188292417393344826321918626084500752504594768116117495264933 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (76993420061642289028182240005871332917064349065893370038538589615201188292417393344826321918626084500752504594768116117495264933 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanP6) / (13 : Rat)) = N3.frac (76993420061642289028182240005871332917064349065893370038538589615201188292417393344826321918626084500752504594768116117495264933) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((61534028662044591284311277070821359958234725126771618781612000938395956179510140387985805300231986661452719590730002667816878952395969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (76993420061642289028182240005871332917064349065893370038538589615201188292417393344826321918626084500752504594768116117495264933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanH0) - ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanP6) / (13 : Rat))) = N3.frac (967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((61534028662044591284311277070821359958234725126771618781612000938395956179510140387985805300231986661452719590730002667816878952395969 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (76993420061642289028182240005871332917064349065893370038538589615201188292417393344826321918626084500752504594768116117495264933 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (967070988447880432815463947272898366022506243571101584224516741092062155300855006000023348455195160316670466012287417359501011062985149034304302107449256451917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanH0) + ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanP6) / (13 : Rat))) = N3.frac (967070988447880432815463947272898366022506243571101584224516741092062155300855006000023348455195160316670466012287417359501011062985149034304302107449256451917) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3438662187 : Int) * 1099511627776 - (6877324373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P06AtanUp - q11EdgeS005G030082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((967070988447880432815463947272898366022506243571101584224516741092062155300855006000023348455195160316670466012287417359501011062985149034304302107449256451917 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanH0) + ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P06AtanUp - q11EdgeS005G030082P06AtanDown)) = N3.frac (967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082P06AtanSeries.lo = N3.frac (967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e0180ce577561c
  have hBridge52 : q11EdgeS005G030082P06AtanSeries.hi = N3.frac (967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6ffad4387703aaf
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanH0) - ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanP6) / (13 : Rat))) = q11EdgeS005G030082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanH0) + ((q11EdgeS005G030082P06AtanDown * q11EdgeS005G030082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P06AtanUp - q11EdgeS005G030082P06AtanDown)) = q11EdgeS005G030082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_682d04daa045dd4f : q11EdgeS005G030082P06AtanShifted.lo = N3.frac (6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f0395f517e4e2ee : q11EdgeS005G030082P06AtanShifted.hi = N3.frac (1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanShifted_exact : atanS q11EdgeS005G030082P06AtanReduced = q11EdgeS005G030082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P06AtanReduced q11EdgeS005G030082P06AtanRatio q11EdgeS005G030082P06AtanIndex q11EdgeS005G030082P06AtanSeries q11EdgeS005G030082P06AtanShifted
    q11EdgeS005G030082P06AtanIndex_exact q11EdgeS005G030082P06AtanRatio_exact q11EdgeS005G030082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P06AtanSeries.lo = N3.frac (967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22e0180ce577561c
  have hBridge9 : q11EdgeS005G030082P06AtanSeries.hi = N3.frac (967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6ffad4387703aaf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (967070988447880432815463946739333964995325180605798660983828403976806216274213951632950922421850925450217930132641006463422245472770292192561257413207070466227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G030082P06AtanSeries.lo) = N3.frac (6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (967070988588499596264447817335482413238539419813547187560860366582512880547179875975159690813514348729165461853181821471864772391310603098777842919071097429837 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G030082P06AtanSeries.hi) = N3.frac (1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P06AtanShifted.lo = N3.frac (6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_682d04daa045dd4f
  have hBridge21 : q11EdgeS005G030082P06AtanShifted.hi = N3.frac (1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0395f517e4e2ee
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G030082P06AtanSeries.lo) = q11EdgeS005G030082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G030082P06AtanSeries.hi) = q11EdgeS005G030082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e8f3bc05b49f6a1f : q11EdgeS005G030082P06AtanPositive.lo = N3.frac (3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_080ffe69f0d8d164 : q11EdgeS005G030082P06AtanPositive.hi = N3.frac (16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P06AtanPositive_exact : atanP q11EdgeS005G030082P06AtanMagnitude = q11EdgeS005G030082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P06AtanMagnitude q11EdgeS005G030082P06AtanReduced q11EdgeS005G030082P06AtanShifted q11EdgeS005G030082P06AtanPositive
    q11EdgeS005G030082P06AtanReduced_exact q11EdgeS005G030082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P06AtanMagnitude = N3.frac (27001746310755440041) (13712651675000000000) := by simp only [q11EdgeS005G030082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (13712651675000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 13712651675000000000 < (27001746310755440041 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082P06AtanShifted.lo = N3.frac (6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_682d04daa045dd4f
  have hBridge24 : q11EdgeS005G030082P06AtanShifted.hi = N3.frac (1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0395f517e4e2ee
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1385741100844045430672512329510924597486050520998482423428685810944707047021825590250444406748930532121716676052822826038666840781688875999149222810446227824088135899515720281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P06AtanShifted.hi) = N3.frac (3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6928705504206816664890233816677658408272528787171380622496118528910128838209327390529707388669833369330423487111177344950975168121638756127628050556539110590903602685579600963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P06AtanShifted.lo) = N3.frac (16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082P06AtanPositive.lo = N3.frac (3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8f3bc05b49f6a1f
  have hBridge46 : q11EdgeS005G030082P06AtanPositive.hi = N3.frac (16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_080ffe69f0d8d164
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P06AtanShifted.hi) = q11EdgeS005G030082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P06AtanShifted.lo) = q11EdgeS005G030082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082P06AtanValue_exact : atanI q11EdgeS005G030082P06AtanArgument = q11EdgeS005G030082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P06AtanArgument q11EdgeS005G030082P06AtanMagnitude q11EdgeS005G030082P06AtanPositive q11EdgeS005G030082P06AtanValue
    q11EdgeS005G030082P06AtanMagnitude_exact q11EdgeS005G030082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P06AtanArgument = N3.frac (-27001746310755440041) (13712651675000000000) := by simp only [q11EdgeS005G030082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (13712651675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-27001746310755440041 : Int) * 1 < (0 : Int) * 13712651675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P06AtanPositive.lo = N3.frac (3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8f3bc05b49f6a1f
  have hBridge10 : q11EdgeS005G030082P06AtanPositive.hi = N3.frac (16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_080ffe69f0d8d164
  have hBridge11 : (-q11EdgeS005G030082P06AtanPositive.hi) = N3.frac (-16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1210445654206 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7911875719121683874741553710146301402558808366434364668666474106655598583762968741164607259622172593367564302627562142692074774014593058902818752861195332994999910758160007168 rfl
  have hInt14 : (-16232667474253680265156459751154080903924276091707345537297463118244493242696511691916843732459578264818611789541085925838684892681356310978780817082630537317624908809198132157 : Int) * 1099511627776 < ((-1210445654206 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6833112274146487178732859279213618978601055729966620675561011860933436102141887791307082871259862682518604766025032197168944358096347694105899599665148859005000089241839992831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P06AtanPositive.hi)) = N3.frac (-1210445654206) 1099511627776 := root129_rdn_cert (-1210445654206 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P06AtanPositive.lo) = N3.frac (-3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1210445654204 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1582375163279079686157002231574076365666516306034841851927971186597362458989561959089049167688975223657012470951392174959664706555861677515852748846029917765918827513668173823 rfl
  have hInt19 : (-3246533494848053955322081396062155093899836041787902888148870654389816383815114740271276782791046938175618689146747792843379002310257543082271531585276761004608848046913482151 : Int) * 1099511627776 ≤ (-1210445654204 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1366622435374554524537880366297907710565456513245355216917526006920444478191409347405288858487431831520221342779126693012539119866326473085890921659238920634081172486331826176 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P06AtanPositive.lo)) = N3.frac (-1210445654204) 1099511627776 := root129_rup_cert (-1210445654204 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P06AtanValue.lo = N3.frac (-605222827103) (549755813888) := by simp only [q11EdgeS005G030082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P06AtanValue.hi = N3.frac (-302611413551) (274877906944) := by simp only [q11EdgeS005G030082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1210445654206 : Int) * 549755813888 = (-605222827103 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P06AtanPositive.hi)) = q11EdgeS005G030082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1210445654204 : Int) * 274877906944 = (-302611413551 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P06AtanPositive.lo)) = q11EdgeS005G030082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P06 : EV := ⟨⟨((348396112015 : Rat) / 1099511627776), ((43549514003 : Rat) / 137438953472)⟩, ⟨((282220871933 : Rat) / 2199023255552), ((141110435973 : Rat) / 1099511627776)⟩, ⟨((-605222827103 : Rat) / 549755813888), ((-302611413551 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G030082P06AtU_exact : edge q11EdgeS005G030082P06U q11EdgeS005G030082Y = q11EdgeS005G030082P06 := by
  refine q11Edge082_exact q11EdgeS005G030082P06U q11EdgeS005G030082Y q11EdgeS005G030082P06LogArgument q11EdgeS005G030082P06AtanArgument q11EdgeS005G030082P06LogValue q11EdgeS005G030082P06AtanValue q11EdgeS005G030082P06
    q11EdgeS005G030082P06LogArgument_exact q11EdgeS005G030082P06AtanArgument_exact q11EdgeS005G030082P06LogValue_exact q11EdgeS005G030082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P06U = N3.frac (-23734535007154031796039) (23413567211923171445000) := by simp only [q11EdgeS005G030082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-23734535007154031796039 : Int) * 1 < (0 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P06LogValue.lo = N3.frac (282220871933) (1099511627776) := by simp only [q11EdgeS005G030082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P06LogValue.hi = N3.frac (141110435973) (549755813888) := by simp only [q11EdgeS005G030082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (282220871933 : Int) * (2199023255552 : Int) = (282220871933 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.lo) = N3.frac (282220871933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (141110435973 : Int) * (1099511627776 : Int) = (141110435973 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.hi) = N3.frac (141110435973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P06AtanValue.lo = N3.frac (-605222827103) (549755813888) := by simp only [q11EdgeS005G030082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P06AtanValue.hi = N3.frac (-302611413551) (274877906944) := by simp only [q11EdgeS005G030082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((141110435973 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-958401191803 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.hi) - (1 : Rat)) = N3.frac (-958401191803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-23734535007154031796039 : Int) * (-958401191803 : Int) * (25743489397224428190944272056320000 : Int) = (22747206637746449204520334214668317 : Int) * 23413567211923171445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.hi) - (1 : Rat))) = N3.frac (22747206637746449204520334214668317) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-605222827103 : Int) * (40224202183163169048350425088 : Int) = (-22796891957342823617107734375 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P06AtanValue.lo) = N3.frac (-22796891957342823617107734375) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((22747206637746449204520334214668317 : Int) * 40224202183163169048350425088 + (-22796891957342823617107734375 : Int) * 25743489397224428190944272056320000) * (25743489397224428190944272056320000 : Int) = (8157195785047042089571384214668317 : Int) * 25743489397224428190944272056320000 * 40224202183163169048350425088 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P06AtanValue.lo)) = N3.frac (8157195785047042089571384214668317) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((282220871933 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1916802383619 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1916802383619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-23734535007154031796039 : Int) * (-1916802383619 : Int) * (51486978794448856381888544112640000 : Int) = (45494413275801447364133670842685141 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.lo) - (1 : Rat))) = N3.frac (45494413275801447364133670842685141) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-302611413551 : Int) * (20112101091581584524175212544 : Int) = (-11398445978652578338518984375 : Int) * 4682713442384634289 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P06AtanValue.hi) = N3.frac (-11398445978652578338518984375) (20112101091581584524175212544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((45494413275801447364133670842685141 : Int) * 20112101091581584524175212544 + (-11398445978652578338518984375 : Int) * 51486978794448856381888544112640000) * (51486978794448856381888544112640000 : Int) = (16314391570450846817525070842685141 : Int) * 51486978794448856381888544112640000 * 20112101091581584524175212544 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P06AtanValue.hi)) = N3.frac (16314391570450846817525070842685141) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25743489397224428190944272056320000 : Nat) := by decide +kernel
  have hInt79 : (348396112015 : Int) * 25743489397224428190944272056320000 ≤ (8157195785047042089571384214668317 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8157195785047042089571384214668317 : Int) * 1099511627776 < ((348396112015 : Int)+1) * 25743489397224428190944272056320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P06AtanValue.lo))) = N3.frac (348396112015) 1099511627776 := root129_rdn_cert (348396112015 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (51486978794448856381888544112640000 : Nat) := by decide +kernel
  have hInt83 : ((348396112024 : Int)-1) * 51486978794448856381888544112640000 < (16314391570450846817525070842685141 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (16314391570450846817525070842685141 : Int) * 1099511627776 ≤ (348396112024 : Int) * 51486978794448856381888544112640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P06AtanValue.hi))) = N3.frac (348396112024) 1099511627776 := root129_rup_cert (348396112024 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P06.g.lo = N3.frac (348396112015) (1099511627776) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (348396112015 : Int) * 1099511627776 = (348396112015 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P06AtanValue.lo))) = q11EdgeS005G030082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P06.g.hi = N3.frac (43549514003) (137438953472) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (348396112024 : Int) * 137438953472 = (43549514003 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P06AtanValue.hi))) = q11EdgeS005G030082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P06.l.lo = N3.frac (282220871933) (2199023255552) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (282220871933 : Int) * 2199023255552 = (282220871933 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.lo) = q11EdgeS005G030082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P06.l.hi = N3.frac (141110435973) (1099511627776) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (141110435973 : Int) * 1099511627776 = (141110435973 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P06LogValue.hi) = q11EdgeS005G030082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P06.a.lo = N3.frac (-605222827103) (549755813888) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-605222827103 : Int) * 549755813888 = (-605222827103 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P06AtanValue.lo = q11EdgeS005G030082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P06.a.hi = N3.frac (-302611413551) (274877906944) := by simp only [q11EdgeS005G030082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-302611413551 : Int) * 274877906944 = (-302611413551 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P06AtanValue.hi = q11EdgeS005G030082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P06_exact : edge (q11EdgeS005G030082X - pinnedEdge 6) q11EdgeS005G030082Y = q11EdgeS005G030082P06 := by
  rw [q11EdgeS005G030082P06U_exact]
  exact q11EdgeS005G030082P06AtU_exact

end Li2Lean.P0.Q11Data
end
