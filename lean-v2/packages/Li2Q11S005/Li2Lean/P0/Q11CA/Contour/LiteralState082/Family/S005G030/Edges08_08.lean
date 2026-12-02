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

def q11EdgeS005G030082P08U : Rat := ((-29587926810134824657289 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082P08LogArgument : Rat := ((1020730366441953019502524332724393096300829521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082P08AtanArgument : Rat := ((-501490284917539400971 : Rat) / 204295268175000000000)
theorem q11EdgeS005G030082P08U_exact : q11EdgeS005G030082X - pinnedEdge 8 = q11EdgeS005G030082P08U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (40 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (-29587926810134824657289 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 8) = N3.frac (-29587926810134824657289) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P08U = N3.frac (-29587926810134824657289) (23413567211923171445000) := by simp only [q11EdgeS005G030082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-29587926810134824657289 : Int) * 23413567211923171445000 = (-29587926810134824657289 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 8) = q11EdgeS005G030082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P08LogArgument_exact : q11EdgeS005G030082P08U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P08LogArgument := by
  have hBridge1 : q11EdgeS005G030082P08U = N3.frac (-29587926810134824657289) (23413567211923171445000) := by simp only [q11EdgeS005G030082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-29587926810134824657289 : Int) * (-29587926810134824657289 : Int) * (548195129587243791871419225306863388025000000 : Int) = (875445412921895140284118707724393096300829521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P08U * q11EdgeS005G030082P08U) = N3.frac (875445412921895140284118707724393096300829521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08U ^ 2) = (q11EdgeS005G030082P08U * q11EdgeS005G030082P08U) := pow_two q11EdgeS005G030082P08U
  have hBridge8 : (q11EdgeS005G030082P08U ^ 2) = N3.frac (875445412921895140284118707724393096300829521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((875445412921895140284118707724393096300829521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (1020730366441953019502524332724393096300829521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P08U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (1020730366441953019502524332724393096300829521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P08LogArgument = N3.frac (1020730366441953019502524332724393096300829521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1020730366441953019502524332724393096300829521 : Int) * 548195129587243791871419225306863388025000000 = (1020730366441953019502524332724393096300829521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P08U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P08AtanArgument_exact : q11EdgeS005G030082P08U / q11EdgeS005G030082Y = q11EdgeS005G030082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P08U = N3.frac (-29587926810134824657289) (23413567211923171445000) := by simp only [q11EdgeS005G030082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (204295268175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-29587926810134824657289 : Int) * 4682713442384634289 * (204295268175000000000 : Int) = (-501490284917539400971 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P08U / q11EdgeS005G030082Y) = N3.frac (-501490284917539400971) (204295268175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P08AtanArgument = N3.frac (-501490284917539400971) (204295268175000000000) := by simp only [q11EdgeS005G030082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (204295268175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (204295268175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-501490284917539400971 : Int) * 204295268175000000000 = (-501490284917539400971 : Int) * 204295268175000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P08U / q11EdgeS005G030082Y) = q11EdgeS005G030082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P08LogK : Int := 1
def q11EdgeS005G030082P08LogDown : Rat := ((1023636335087 : Rat) / 1099511627776)
def q11EdgeS005G030082P08LogUp : Rat := ((63977270943 : Rat) / 68719476736)
def q11EdgeS005G030082P08LogY : Rat := ((-75875292689 : Rat) / 2123147962863)
theorem q11EdgeS005G030082P08LogK_exact : logRed q11EdgeS005G030082P08LogArgument = q11EdgeS005G030082P08LogK := by
  have hBridge1 : q11EdgeS005G030082P08LogArgument = N3.frac (1020730366441953019502524332724393096300829521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-17757271746997130928263538546190848382847119 : Int) * 1020730366441953019502524332724393096300829521 + (33063749601294321297622120917405347637729257 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P08LogArgument.num = (1020730366441953019502524332724393096300829521 : Int) ∧ q11EdgeS005G030082P08LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (-17757271746997130928263538546190848382847119) (33063749601294321297622120917405347637729257) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1020730366441953019502524332724393096300829521 := by decide +kernel
  have hInt6 : (1020730366441953019502524332724393096300829521 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1020730366441953019502524332724393096300829521 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 548195129587243791871419225306863388025000000 := by decide +kernel
  have hInt9 : (548195129587243791871419225306863388025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 548195129587243791871419225306863388025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1096390259174487583742838450613726776050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1020730366441953019502524332724393096300829521 : Int) * 1 * (1096390259174487583742838450613726776050000000 : Int) = (1020730366441953019502524332724393096300829521 : Int) * 548195129587243791871419225306863388025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P08LogArgument / pow2z (1 : Int)) = N3.frac (1020730366441953019502524332724393096300829521) (1096390259174487583742838450613726776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1096390259174487583742838450613726776050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1020730366441953019502524332724393096300829521 : Int) * 3 ≤ (4 : Int) * 1096390259174487583742838450613726776050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1096390259174487583742838450613726776050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1096390259174487583742838450613726776050000000 ≤ (1020730366441953019502524332724393096300829521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1020730366441953019502524332724393096300829521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G030082P08LogDown_exact : rdn (q11EdgeS005G030082P08LogArgument / pow2z q11EdgeS005G030082P08LogK) = q11EdgeS005G030082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogArgument = N3.frac (1020730366441953019502524332724393096300829521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1096390259174487583742838450613726776050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1020730366441953019502524332724393096300829521 : Int) * 1 * (1096390259174487583742838450613726776050000000 : Int) = (1020730366441953019502524332724393096300829521 : Int) * 548195129587243791871419225306863388025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P08LogArgument / pow2z q11EdgeS005G030082P08LogK) = N3.frac (1020730366441953019502524332724393096300829521) (1096390259174487583742838450613726776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1096390259174487583742838450613726776050000000 : Nat) := by decide +kernel
  have hInt17 : (1023636335087 : Int) * 1096390259174487583742838450613726776050000000 ≤ (1020730366441953019502524332724393096300829521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1020730366441953019502524332724393096300829521 : Int) * 1099511627776 < ((1023636335087 : Int)+1) * 1096390259174487583742838450613726776050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082P08LogArgument / pow2z q11EdgeS005G030082P08LogK)) = N3.frac (1023636335087) 1099511627776 := root129_rdn_cert (1023636335087 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P08LogDown = N3.frac (1023636335087) (1099511627776) := by simp only [q11EdgeS005G030082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1023636335087 : Int) * 1099511627776 = (1023636335087 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082P08LogArgument / pow2z q11EdgeS005G030082P08LogK)) = q11EdgeS005G030082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P08LogUp_exact : rup (q11EdgeS005G030082P08LogArgument / pow2z q11EdgeS005G030082P08LogK) = q11EdgeS005G030082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogArgument = N3.frac (1020730366441953019502524332724393096300829521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1096390259174487583742838450613726776050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1020730366441953019502524332724393096300829521 : Int) * 1 * (1096390259174487583742838450613726776050000000 : Int) = (1020730366441953019502524332724393096300829521 : Int) * 548195129587243791871419225306863388025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P08LogArgument / pow2z q11EdgeS005G030082P08LogK) = N3.frac (1020730366441953019502524332724393096300829521) (1096390259174487583742838450613726776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1096390259174487583742838450613726776050000000 : Nat) := by decide +kernel
  have hInt17 : ((1023636335088 : Int)-1) * 1096390259174487583742838450613726776050000000 < (1020730366441953019502524332724393096300829521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1020730366441953019502524332724393096300829521 : Int) * 1099511627776 ≤ (1023636335088 : Int) * 1096390259174487583742838450613726776050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082P08LogArgument / pow2z q11EdgeS005G030082P08LogK)) = N3.frac (1023636335088) 1099511627776 := root129_rup_cert (1023636335088 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P08LogUp = N3.frac (63977270943) (68719476736) := by simp only [q11EdgeS005G030082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1023636335088 : Int) * 68719476736 = (63977270943 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082P08LogArgument / pow2z q11EdgeS005G030082P08LogK)) = q11EdgeS005G030082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P08LogY_exact : logCoordinate q11EdgeS005G030082P08LogDown = q11EdgeS005G030082P08LogY := by
  have hBridge1 : q11EdgeS005G030082P08LogDown = N3.frac (1023636335087) (1099511627776) := by simp only [q11EdgeS005G030082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1023636335087 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-75875292689 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P08LogDown - (1 : Rat)) = N3.frac (-75875292689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1023636335087 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2123147962863 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P08LogDown + (1 : Rat)) = N3.frac (2123147962863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-75875292689 : Int) * 1099511627776 * (2123147962863 : Int) = (-75875292689 : Int) * 1099511627776 * (2123147962863 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P08LogDown - (1 : Rat)) / (q11EdgeS005G030082P08LogDown + (1 : Rat))) = N3.frac (-75875292689) (2123147962863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P08LogDown = ((q11EdgeS005G030082P08LogDown - (1 : Rat)) / (q11EdgeS005G030082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P08LogDown = N3.frac (-75875292689) (2123147962863) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-75875292689 : Int) * 2123147962863 = (-75875292689 : Int) * 2123147962863 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P08LogDown = q11EdgeS005G030082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P08LogH0 : Rat := ((102411868762433257983523538075510215311724884826895295906751913623045992501200897026567507566848070993742213810678607113042964 : Rat) / 102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695)
def q11EdgeS005G030082P08LogH1 : Rat := ((7575590590895236929783123586252109173304046953988460079732396706459521723645245113341749511975540189 : Rat) / 22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655)
def q11EdgeS005G030082P08LogH2 : Rat := ((1008487802426013280809478487844132387871048251343801863348534055151551397024 : Rat) / 5037838691582680569303189135408004395255743871009068570070638642295258753495)
def q11EdgeS005G030082P08LogH3 : Rat := ((223740892777717591695280724568681906959651759851255 : Rat) / 1564630423137003586089429891529093257117034693990797)
def q11EdgeS005G030082P08LogH4 : Rat := ((5515238170518683094486772 : Rat) / 49585329994302375098724459)
def q11EdgeS005G030082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P08LogP1 : Rat := ((5757060040641416850721 : Rat) / 4507757272209306827156769)
def q11EdgeS005G030082P08LogP2 : Rat := ((33143740311550152240948444154068845598219841 : Rat) / 20319875625155890728434154435442769572948502519361)
def q11EdgeS005G030082P08LogP3 : Rat := ((190810502945021485454029893571598606229868923618083813698037355361 : Rat) / 91597067119685101260057984280145534459195343109255792183102520769004704609)
def q11EdgeS005G030082P08LogP4 : Rat := ((1098507521839474582732322534252108379998559015336958041203512901722913275774268166065281 : Rat) / 412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321)
def q11EdgeS005G030082P08LogP5 : Rat := ((6324173758326067649995533994091836327492848374931197144304911999562305374410742727411046146437356781117917601 : Rat) / 1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849)
def q11EdgeS005G030082P08LogP6 : Rat := ((36408648034132052973603891800547839715434515042731578023138253565751090996627622346375777805577042468712842329181892465378995440321 : Rat) / 8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881)
theorem q11EdgeS005G030082P08LogH6_exact : hsum (q11EdgeS005G030082P08LogY ^ 2) 6 0 = q11EdgeS005G030082P08LogH6 := by
  have hBridge1 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge8 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P08LogH5_exact : hsum (q11EdgeS005G030082P08LogY ^ 2) 5 1 = q11EdgeS005G030082P08LogH5 := by
  have hBridge1 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge8 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5757060040641416850721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4507757272209306827156769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH6)) = q11EdgeS005G030082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 5 0 q11EdgeS005G030082P08LogH6 q11EdgeS005G030082P08LogH5 q11EdgeS005G030082P08LogH6_exact hBridge32
theorem q11EdgeS005G030082P08LogH4_exact : hsum (q11EdgeS005G030082P08LogY ^ 2) 4 2 = q11EdgeS005G030082P08LogH4 := by
  have hBridge1 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge8 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogH4 = N3.frac (5515238170518683094486772) (49585329994302375098724459) := by simp only [q11EdgeS005G030082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49585329994302375098724459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5757060040641416850721 : Int) * (1 : Int) * (49585329994302375098724459 : Int) = (5757060040641416850721 : Int) * 4507757272209306827156769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH5) = N3.frac (5757060040641416850721) (49585329994302375098724459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49585329994302375098724459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (49585329994302375098724459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49585329994302375098724459 + (5757060040641416850721 : Int) * 9) * (49585329994302375098724459 : Int) = (5515238170518683094486772 : Int) * 9 * 49585329994302375098724459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH5)) = N3.frac (5515238170518683094486772) (49585329994302375098724459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49585329994302375098724459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (49585329994302375098724459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5515238170518683094486772 : Int) * 49585329994302375098724459 = (5515238170518683094486772 : Int) * 49585329994302375098724459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH5)) = q11EdgeS005G030082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 4 1 q11EdgeS005G030082P08LogH5 q11EdgeS005G030082P08LogH4 q11EdgeS005G030082P08LogH5_exact hBridge32
theorem q11EdgeS005G030082P08LogH3_exact : hsum (q11EdgeS005G030082P08LogY ^ 2) 3 3 = q11EdgeS005G030082P08LogH3 := by
  have hBridge1 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge8 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogH3 = N3.frac (223740892777717591695280724568681906959651759851255) (1564630423137003586089429891529093257117034693990797) := by simp only [q11EdgeS005G030082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P08LogH4 = N3.frac (5515238170518683094486772) (49585329994302375098724459) := by simp only [q11EdgeS005G030082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (49585329994302375098724459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (223518631876714798012775698789870465302433527712971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5757060040641416850721 : Int) * (5515238170518683094486772 : Int) * (223518631876714798012775698789870465302433527712971 : Int) = (31751557286113383215003682687348808174033162612 : Int) * 4507757272209306827156769 * 49585329994302375098724459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH4) = N3.frac (31751557286113383215003682687348808174033162612) (223518631876714798012775698789870465302433527712971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (223518631876714798012775698789870465302433527712971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1564630423137003586089429891529093257117034693990797 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 223518631876714798012775698789870465302433527712971 + (31751557286113383215003682687348808174033162612 : Int) * 7) * (1564630423137003586089429891529093257117034693990797 : Int) = (223740892777717591695280724568681906959651759851255 : Int) * 7 * 223518631876714798012775698789870465302433527712971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH4)) = N3.frac (223740892777717591695280724568681906959651759851255) (1564630423137003586089429891529093257117034693990797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1564630423137003586089429891529093257117034693990797 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1564630423137003586089429891529093257117034693990797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (223740892777717591695280724568681906959651759851255 : Int) * 1564630423137003586089429891529093257117034693990797 = (223740892777717591695280724568681906959651759851255 : Int) * 1564630423137003586089429891529093257117034693990797 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH4)) = q11EdgeS005G030082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 3 2 q11EdgeS005G030082P08LogH4 q11EdgeS005G030082P08LogH3 q11EdgeS005G030082P08LogH4_exact hBridge32
theorem q11EdgeS005G030082P08LogH2_exact : hsum (q11EdgeS005G030082P08LogY ^ 2) 2 4 = q11EdgeS005G030082P08LogH2 := by
  have hBridge1 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge8 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogH2 = N3.frac (1008487802426013280809478487844132387871048251343801863348534055151551397024) (5037838691582680569303189135408004395255743871009068570070638642295258753495) := by simp only [q11EdgeS005G030082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P08LogH3 = N3.frac (223740892777717591695280724568681906959651759851255) (1564630423137003586089429891529093257117034693990797) := by simp only [q11EdgeS005G030082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1564630423137003586089429891529093257117034693990797 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1007567738316536113860637827081600879051148774201813714014127728459051750699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5757060040641416850721 : Int) * (223740892777717591695280724568681906959651759851255 : Int) * (1007567738316536113860637827081600879051148774201813714014127728459051750699 : Int) = (184012821895433389768132152506301763979895428397629866881265338499929265 : Int) * 4507757272209306827156769 * 1564630423137003586089429891529093257117034693990797 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH3) = N3.frac (184012821895433389768132152506301763979895428397629866881265338499929265) (1007567738316536113860637827081600879051148774201813714014127728459051750699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1007567738316536113860637827081600879051148774201813714014127728459051750699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5037838691582680569303189135408004395255743871009068570070638642295258753495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1007567738316536113860637827081600879051148774201813714014127728459051750699 + (184012821895433389768132152506301763979895428397629866881265338499929265 : Int) * 5) * (5037838691582680569303189135408004395255743871009068570070638642295258753495 : Int) = (1008487802426013280809478487844132387871048251343801863348534055151551397024 : Int) * 5 * 1007567738316536113860637827081600879051148774201813714014127728459051750699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH3)) = N3.frac (1008487802426013280809478487844132387871048251343801863348534055151551397024) (5037838691582680569303189135408004395255743871009068570070638642295258753495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5037838691582680569303189135408004395255743871009068570070638642295258753495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5037838691582680569303189135408004395255743871009068570070638642295258753495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1008487802426013280809478487844132387871048251343801863348534055151551397024 : Int) * 5037838691582680569303189135408004395255743871009068570070638642295258753495 = (1008487802426013280809478487844132387871048251343801863348534055151551397024 : Int) * 5037838691582680569303189135408004395255743871009068570070638642295258753495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH3)) = q11EdgeS005G030082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 2 3 q11EdgeS005G030082P08LogH3 q11EdgeS005G030082P08LogH2 q11EdgeS005G030082P08LogH3_exact hBridge32
theorem q11EdgeS005G030082P08LogH1_exact : hsum (q11EdgeS005G030082P08LogY ^ 2) 1 5 = q11EdgeS005G030082P08LogH1 := by
  have hBridge1 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge8 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogH1 = N3.frac (7575590590895236929783123586252109173304046953988460079732396706459521723645245113341749511975540189) (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655) := by simp only [q11EdgeS005G030082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P08LogH2 = N3.frac (1008487802426013280809478487844132387871048251343801863348534055151551397024) (5037838691582680569303189135408004395255743871009068570070638642295258753495) := by simp only [q11EdgeS005G030082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5037838691582680569303189135408004395255743871009068570070638642295258753495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5757060040641416850721 : Int) * (1008487802426013280809478487844132387871048251343801863348534055151551397024 : Int) * (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 : Int) = (5805924828821077185680182957791217035961573237670123436391361448924181001060372744416502011654304 : Int) * 4507757272209306827156769 * 5037838691582680569303189135408004395255743871009068570070638642295258753495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH2) = N3.frac (5805924828821077185680182957791217035961573237670123436391361448924181001060372744416502011654304) (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 + (5805924828821077185680182957791217035961573237670123436391361448924181001060372744416502011654304 : Int) * 3) * (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 : Int) = (7575590590895236929783123586252109173304046953988460079732396706459521723645245113341749511975540189 : Int) * 3 * 22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH2)) = N3.frac (7575590590895236929783123586252109173304046953988460079732396706459521723645245113341749511975540189) (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7575590590895236929783123586252109173304046953988460079732396706459521723645245113341749511975540189 : Int) * 22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 = (7575590590895236929783123586252109173304046953988460079732396706459521723645245113341749511975540189 : Int) * 22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH2)) = q11EdgeS005G030082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 1 4 q11EdgeS005G030082P08LogH2 q11EdgeS005G030082P08LogH1 q11EdgeS005G030082P08LogH2_exact hBridge32
theorem q11EdgeS005G030082P08LogH0_exact : hsum (q11EdgeS005G030082P08LogY ^ 2) 0 6 = q11EdgeS005G030082P08LogH0 := by
  have hBridge1 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge8 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P08LogH0 = N3.frac (102411868762433257983523538075510215311724884826895295906751913623045992501200897026567507566848070993742213810678607113042964) (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695) := by simp only [q11EdgeS005G030082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P08LogH1 = N3.frac (7575590590895236929783123586252109173304046953988460079732396706459521723645245113341749511975540189) (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655) := by simp only [q11EdgeS005G030082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5757060040641416850721 : Int) * (7575590590895236929783123586252109173304046953988460079732396706459521723645245113341749511975540189 : Int) * (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 : Int) = (43613129875102067813950369032334139227574326766575238749594185826704104848604662879869475779909663551685737223211149126269 : Int) * 4507757272209306827156769 * 22709353998199247557792330209882953868804256142252369868888016035031792627932554221791999029891657655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH1) = N3.frac (43613129875102067813950369032334139227574326766575238749594185826704104848604662879869475779909663551685737223211149126269) (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 + (43613129875102067813950369032334139227574326766575238749594185826704104848604662879869475779909663551685737223211149126269 : Int) * 1) * (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 : Int) = (102411868762433257983523538075510215311724884826895295906751913623045992501200897026567507566848070993742213810678607113042964 : Int) * 1 * 102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH1)) = N3.frac (102411868762433257983523538075510215311724884826895295906751913623045992501200897026567507566848070993742213810678607113042964) (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (102411868762433257983523538075510215311724884826895295906751913623045992501200897026567507566848070993742213810678607113042964 : Int) * 102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 = (102411868762433257983523538075510215311724884826895295906751913623045992501200897026567507566848070993742213810678607113042964 : Int) * 102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P08LogY ^ 2) * q11EdgeS005G030082P08LogH1)) = q11EdgeS005G030082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 0 5 q11EdgeS005G030082P08LogH1 q11EdgeS005G030082P08LogH0 q11EdgeS005G030082P08LogH1_exact hBridge32
theorem q11EdgeS005G030082P08LogP0_exact : (q11EdgeS005G030082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P08LogP0 := by
  have hBridge1 : q11EdgeS005G030082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P08LogP1_exact : (q11EdgeS005G030082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P08LogP1 := by
  have hBridge1 : q11EdgeS005G030082P08LogP1 = N3.frac (5757060040641416850721) (4507757272209306827156769) := by simp only [q11EdgeS005G030082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge10 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5757060040641416850721 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 1 * 4507757272209306827156769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P08LogP0 * (q11EdgeS005G030082P08LogY ^ 2)) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5757060040641416850721 : Int) * 4507757272209306827156769 = (5757060040641416850721 : Int) * 4507757272209306827156769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P08LogP0 * (q11EdgeS005G030082P08LogY ^ 2)) = q11EdgeS005G030082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 0 q11EdgeS005G030082P08LogP0 q11EdgeS005G030082P08LogP1 q11EdgeS005G030082P08LogP0_exact hBridge19
theorem q11EdgeS005G030082P08LogP2_exact : (q11EdgeS005G030082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P08LogP2 := by
  have hBridge1 : q11EdgeS005G030082P08LogP2 = N3.frac (33143740311550152240948444154068845598219841) (20319875625155890728434154435442769572948502519361) := by simp only [q11EdgeS005G030082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P08LogP1 = N3.frac (5757060040641416850721) (4507757272209306827156769) := by simp only [q11EdgeS005G030082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge10 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge9.trans hBridge8
  have hInt11 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20319875625155890728434154435442769572948502519361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5757060040641416850721 : Int) * (5757060040641416850721 : Int) * (20319875625155890728434154435442769572948502519361 : Int) = (33143740311550152240948444154068845598219841 : Int) * 4507757272209306827156769 * 4507757272209306827156769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P08LogP1 * (q11EdgeS005G030082P08LogY ^ 2)) = N3.frac (33143740311550152240948444154068845598219841) (20319875625155890728434154435442769572948502519361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20319875625155890728434154435442769572948502519361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20319875625155890728434154435442769572948502519361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33143740311550152240948444154068845598219841 : Int) * 20319875625155890728434154435442769572948502519361 = (33143740311550152240948444154068845598219841 : Int) * 20319875625155890728434154435442769572948502519361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P08LogP1 * (q11EdgeS005G030082P08LogY ^ 2)) = q11EdgeS005G030082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 1 q11EdgeS005G030082P08LogP1 q11EdgeS005G030082P08LogP2 q11EdgeS005G030082P08LogP1_exact hBridge19
theorem q11EdgeS005G030082P08LogP3_exact : (q11EdgeS005G030082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P08LogP3 := by
  have hBridge1 : q11EdgeS005G030082P08LogP3 = N3.frac (190810502945021485454029893571598606229868923618083813698037355361) (91597067119685101260057984280145534459195343109255792183102520769004704609) := by simp only [q11EdgeS005G030082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P08LogP2 = N3.frac (33143740311550152240948444154068845598219841) (20319875625155890728434154435442769572948502519361) := by simp only [q11EdgeS005G030082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge10 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge9.trans hBridge8
  have hInt11 : (20319875625155890728434154435442769572948502519361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (91597067119685101260057984280145534459195343109255792183102520769004704609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33143740311550152240948444154068845598219841 : Int) * (5757060040641416850721 : Int) * (91597067119685101260057984280145534459195343109255792183102520769004704609 : Int) = (190810502945021485454029893571598606229868923618083813698037355361 : Int) * 20319875625155890728434154435442769572948502519361 * 4507757272209306827156769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P08LogP2 * (q11EdgeS005G030082P08LogY ^ 2)) = N3.frac (190810502945021485454029893571598606229868923618083813698037355361) (91597067119685101260057984280145534459195343109255792183102520769004704609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91597067119685101260057984280145534459195343109255792183102520769004704609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (91597067119685101260057984280145534459195343109255792183102520769004704609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (190810502945021485454029893571598606229868923618083813698037355361 : Int) * 91597067119685101260057984280145534459195343109255792183102520769004704609 = (190810502945021485454029893571598606229868923618083813698037355361 : Int) * 91597067119685101260057984280145534459195343109255792183102520769004704609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P08LogP2 * (q11EdgeS005G030082P08LogY ^ 2)) = q11EdgeS005G030082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 2 q11EdgeS005G030082P08LogP2 q11EdgeS005G030082P08LogP3 q11EdgeS005G030082P08LogP2_exact hBridge19
theorem q11EdgeS005G030082P08LogP4_exact : (q11EdgeS005G030082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P08LogP4 := by
  have hBridge1 : q11EdgeS005G030082P08LogP4 = N3.frac (1098507521839474582732322534252108379998559015336958041203512901722913275774268166065281) (412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321) := by simp only [q11EdgeS005G030082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P08LogP3 = N3.frac (190810502945021485454029893571598606229868923618083813698037355361) (91597067119685101260057984280145534459195343109255792183102520769004704609) := by simp only [q11EdgeS005G030082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge10 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge9.trans hBridge8
  have hInt11 : (91597067119685101260057984280145534459195343109255792183102520769004704609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (190810502945021485454029893571598606229868923618083813698037355361 : Int) * (5757060040641416850721 : Int) * (412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321 : Int) = (1098507521839474582732322534252108379998559015336958041203512901722913275774268166065281 : Int) * 91597067119685101260057984280145534459195343109255792183102520769004704609 * 4507757272209306827156769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P08LogP3 * (q11EdgeS005G030082P08LogY ^ 2)) = N3.frac (1098507521839474582732322534252108379998559015336958041203512901722913275774268166065281) (412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1098507521839474582732322534252108379998559015336958041203512901722913275774268166065281 : Int) * 412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321 = (1098507521839474582732322534252108379998559015336958041203512901722913275774268166065281 : Int) * 412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P08LogP3 * (q11EdgeS005G030082P08LogY ^ 2)) = q11EdgeS005G030082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 3 q11EdgeS005G030082P08LogP3 q11EdgeS005G030082P08LogP4 q11EdgeS005G030082P08LogP3_exact hBridge19
theorem q11EdgeS005G030082P08LogP5_exact : (q11EdgeS005G030082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P08LogP5 := by
  have hBridge1 : q11EdgeS005G030082P08LogP5 = N3.frac (6324173758326067649995533994091836327492848374931197144304911999562305374410742727411046146437356781117917601) (1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849) := by simp only [q11EdgeS005G030082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P08LogP4 = N3.frac (1098507521839474582732322534252108379998559015336958041203512901722913275774268166065281) (412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321) := by simp only [q11EdgeS005G030082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge10 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge9.trans hBridge8
  have hInt11 : (412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1098507521839474582732322534252108379998559015336958041203512901722913275774268166065281 : Int) * (5757060040641416850721 : Int) * (1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849 : Int) = (6324173758326067649995533994091836327492848374931197144304911999562305374410742727411046146437356781117917601 : Int) * 412897345421804501050769640179690070341895566222770361252509382455123502326046440396218164179848321 * 4507757272209306827156769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P08LogP4 * (q11EdgeS005G030082P08LogY ^ 2)) = N3.frac (6324173758326067649995533994091836327492848374931197144304911999562305374410742727411046146437356781117917601) (1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6324173758326067649995533994091836327492848374931197144304911999562305374410742727411046146437356781117917601 : Int) * 1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849 = (6324173758326067649995533994091836327492848374931197144304911999562305374410742727411046146437356781117917601 : Int) * 1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P08LogP4 * (q11EdgeS005G030082P08LogY ^ 2)) = q11EdgeS005G030082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 4 q11EdgeS005G030082P08LogP4 q11EdgeS005G030082P08LogP5 q11EdgeS005G030082P08LogP4_exact hBridge19
theorem q11EdgeS005G030082P08LogP6_exact : (q11EdgeS005G030082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P08LogP6 := by
  have hBridge1 : q11EdgeS005G030082P08LogP6 = N3.frac (36408648034132052973603891800547839715434515042731578023138253565751090996627622346375777805577042468712842329181892465378995440321) (8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881) := by simp only [q11EdgeS005G030082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P08LogP5 = N3.frac (6324173758326067649995533994091836327492848374931197144304911999562305374410742727411046146437356781117917601) (1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849) := by simp only [q11EdgeS005G030082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge10 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge9.trans hBridge8
  have hInt11 : (1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6324173758326067649995533994091836327492848374931197144304911999562305374410742727411046146437356781117917601 : Int) * (5757060040641416850721 : Int) * (8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881 : Int) = (36408648034132052973603891800547839715434515042731578023138253565751090996627622346375777805577042468712842329181892465378995440321 : Int) * 1861241011501057380285628867390506930409042009093249466690951262494896152660950770248866147110330206003464146790098108434849 * 4507757272209306827156769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P08LogP5 * (q11EdgeS005G030082P08LogY ^ 2)) = N3.frac (36408648034132052973603891800547839715434515042731578023138253565751090996627622346375777805577042468712842329181892465378995440321) (8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36408648034132052973603891800547839715434515042731578023138253565751090996627622346375777805577042468712842329181892465378995440321 : Int) * 8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881 = (36408648034132052973603891800547839715434515042731578023138253565751090996627622346375777805577042468712842329181892465378995440321 : Int) * 8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P08LogP5 * (q11EdgeS005G030082P08LogY ^ 2)) = q11EdgeS005G030082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08LogY ^ 2) 5 q11EdgeS005G030082P08LogP5 q11EdgeS005G030082P08LogP6 q11EdgeS005G030082P08LogP5_exact hBridge19
def q11EdgeS005G030082P08LogPositive : QI := ⟨((683503042845 : Rat) / 1099511627776), ((683503042847 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082P08LogPositive_exact : logPos q11EdgeS005G030082P08LogArgument q11EdgeS005G030082P08LogK = q11EdgeS005G030082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P08LogArgument q11EdgeS005G030082P08LogK q11EdgeS005G030082P08LogDown q11EdgeS005G030082P08LogUp q11EdgeS005G030082P08LogY q11EdgeS005G030082P08LogH0 q11EdgeS005G030082P08LogP6 q11EdgeS005G030082P08LogPositive
    q11EdgeS005G030082P08LogDown_exact q11EdgeS005G030082P08LogUp_exact q11EdgeS005G030082P08LogY_exact q11EdgeS005G030082P08LogH0_exact q11EdgeS005G030082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P08LogDown = N3.frac (1023636335087) (1099511627776) := by simp only [q11EdgeS005G030082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P08LogUp = N3.frac (63977270943) (68719476736) := by simp only [q11EdgeS005G030082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P08LogY = N3.frac (-75875292689) (2123147962863) := by simp only [q11EdgeS005G030082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P08LogH0 = N3.frac (102411868762433257983523538075510215311724884826895295906751913623045992501200897026567507566848070993742213810678607113042964) (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695) := by simp only [q11EdgeS005G030082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P08LogP6 = N3.frac (36408648034132052973603891800547839715434515042731578023138253565751090996627622346375777805577042468712842329181892465378995440321) (8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881) := by simp only [q11EdgeS005G030082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1023636335087 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2123147962863 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-75875292689 : Int) * 1 < (0 : Int) * 2123147962863 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G030082P08LogY) = N3.frac (75875292689) (2123147962863) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75875292689) (2123147962863))
  have hInt18 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-75875292689 : Int) * (102411868762433257983523538075510215311724884826895295906751913623045992501200897026567507566848070993742213810678607113042964 : Int) * (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 : Int) = (-7770530517177079657327694391000173369786535009685495676082065097459461096737117245880159445651819619845241560300057348412972202932090196 : Int) * 2123147962863 * 102368255632558155915709587706477881172497310500128720668002319437219288396352292363687638091068161330190528073455395963916695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0) = N3.frac (-7770530517177079657327694391000173369786535009685495676082065097459461096737117245880159445651819619845241560300057348412972202932090196) (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7770530517177079657327694391000173369786535009685495676082065097459461096737117245880159445651819619845241560300057348412972202932090196 : Int) * (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 : Int) = (-15541061034354159314655388782000346739573070019370991352164130194918922193474234491760318891303639239690483120600114696825944405864180392 : Int) * 1 * 217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) = N3.frac (-15541061034354159314655388782000346739573070019370991352164130194918922193474234491760318891303639239690483120600114696825944405864180392) (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17813259614342407141801090566322032181386292471317635929185288941480608645077569082696886627809153528083562042233278633446661050266236354693075042237090820928303 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75875292689 : Int) * (36408648034132052973603891800547839715434515042731578023138253565751090996627622346375777805577042468712842329181892465378995440321 : Int) * (17813259614342407141801090566322032181386292471317635929185288941480608645077569082696886627809153528083562042233278633446661050266236354693075042237090820928303 : Int) = (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169 : Int) * 2123147962863 * 8390022704928097492363154683617207875700865578480954185592565629825013819050347540901361211871713537333896496241520993528489858895265070775345842881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) = N3.frac (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169) (17813259614342407141801090566322032181386292471317635929185288941480608645077569082696886627809153528083562042233278633446661050266236354693075042237090820928303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2123147962863 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-75875292689 : Int) * (-75875292689 : Int) * (4507757272209306827156769 : Int) = (5757060040641416850721 : Int) * 2123147962863 * 2123147962863 := by decide +kernel
  have hBridge37 : (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) = N3.frac (5757060040641416850721) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G030082P08LogY ^ 2) = (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogY) := pow_two q11EdgeS005G030082P08LogY
  have hBridge39 : (q11EdgeS005G030082P08LogY ^ 2) = N3.frac (5757060040641416850721) (4507757272209306827156769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4507757272209306827156769 - (5757060040641416850721 : Int) * 1) * (4507757272209306827156769 : Int) = (4502000212168665410306048 : Int) * 1 * 4507757272209306827156769 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2)) = N3.frac (4502000212168665410306048) (4507757272209306827156769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17813259614342407141801090566322032181386292471317635929185288941480608645077569082696886627809153528083562042233278633446661050266236354693075042237090820928303 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4507757272209306827156769 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (17790509497393665529717148214164266338295870519728486492109215415987573113742741769673280645161333644095060122502773537013583965478909744481257295478324488830976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4502000212168665410306048 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169 : Int) * 4507757272209306827156769 * (17790509497393665529717148214164266338295870519728486492109215415987573113742741769673280645161333644095060122502773537013583965478909744481257295478324488830976 : Int) = (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169 : Int) * 17813259614342407141801090566322032181386292471317635929185288941480608645077569082696886627809153528083562042233278633446661050266236354693075042237090820928303 * (4502000212168665410306048 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))) = N3.frac (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169) (17790509497393665529717148214164266338295870519728486492109215415987573113742741769673280645161333644095060122502773537013583965478909744481257295478324488830976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (17790509497393665529717148214164266338295870519728486492109215415987573113742741769673280645161333644095060122502773537013583965478909744481257295478324488830976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169 : Int) * (8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488 : Int) = (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169 : Int) * 1 * 17790509497393665529717148214164266338295870519728486492109215415987573113742741769673280645161333644095060122502773537013583965478909744481257295478324488830976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2)))) = N3.frac (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169) (8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G030082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G030082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G030082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G030082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((63977270943 : Int) * 1099511627776 - (1023636335087 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G030082P08LogUp - q11EdgeS005G030082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1023636335087 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1023636335087 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1023636335087 : Int) = (1 : Int) * 1099511627776 * (1023636335087 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P08LogUp - q11EdgeS005G030082P08LogDown) / q11EdgeS005G030082P08LogDown) = N3.frac (1) (1023636335087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (489239011178325802067221575889517324303136439292533378533003423939658260627925398666015217741936675212614153368826272267873559050670017973234575625653923442851840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-15541061034354159314655388782000346739573070019370991352164130194918922193474234491760318891303639239690483120600114696825944405864180392 : Int) * 8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488 - (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169 : Int) * 217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785) * (489239011178325802067221575889517324303136439292533378533003423939658260627925398666015217741936675212614153368826272267873559050670017973234575625653923442851840 : Int) = (-34982930036994302128743932438511306336269950256195472378949804446465880154164533371180229095107589230400454188912511723390156130978827561413888372921657591529703 : Int) * 217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 * 8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) = N3.frac (-34982930036994302128743932438511306336269950256195472378949804446465880154164533371180229095107589230400454188912511723390156130978827561413888372921657591529703) (489239011178325802067221575889517324303136439292533378533003423939658260627925398666015217741936675212614153368826272267873559050670017973234575625653923442851840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G030082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (489239011178325802067221575889517324303136439292533378533003423939658260627925398666015217741936675212614153368826272267873559050670017973234575625653923442851840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (46657467954475956160280377949668629103006023339513147214222280878034425795357265345193406843370120545636573159105899073397975831095697209666688501897232384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-34982930036994302128743932438511306336269950256195472378949804446465880154164533371180229095107589230400454188912511723390156130978827561413888372921657591529703 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 489239011178325802067221575889517324303136439292533378533003423939658260627925398666015217741936675212614153368826272267873559050670017973234575625653923442851840) * (46657467954475956160280377949668629103006023339513147214222280878034425795357265345193406843370120545636573159105899073397975831095697209666688501897232384000000000000000000000 : Int) = (29004260175819186610079158432677145205550066276394548550634316922008106339263854584606904696143794543527441626121939199308350169058772930006353110855568005738107068918123575753 : Int) * 489239011178325802067221575889517324303136439292533378533003423939658260627925398666015217741936675212614153368826272267873559050670017973234575625653923442851840 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) + ((q11EdgeS005G030082P08LogK : Rat) * L2.lo)) = N3.frac (29004260175819186610079158432677145205550066276394548550634316922008106339263854584606904696143794543527441626121939199308350169058772930006353110855568005738107068918123575753) (46657467954475956160280377949668629103006023339513147214222280878034425795357265345193406843370120545636573159105899073397975831095697209666688501897232384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-15541061034354159314655388782000346739573070019370991352164130194918922193474234491760318891303639239690483120600114696825944405864180392 : Int) * 8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488 + (2762516826000553981448648081516054548955252299680031824568455003613661935490193557473419079378188233852570036819784576729555078347152307113169 : Int) * 217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785) * (163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280 : Int) = (-11660976678998100608289027192816789458972887096476490664624017160554126483878160991225805397062099302774785152437268666535817360267508040387609918244967936360371 : Int) * 217342953408104674189814743478126141800156246690694672985547489060891120780125863652043599927507368803873051978815035966084763243885697785 * 8895254748696832764858574107082133169147935259864243246054607707993786556871370884836640322580666822047530061251386768506791982739454872240628647739162244415488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) = N3.frac (-11660976678998100608289027192816789458972887096476490664624017160554126483878160991225805397062099302774785152437268666535817360267508040387609918244967936360371) (163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1023636335087 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-11660976678998100608289027192816789458972887096476490664624017160554126483878160991225805397062099302774785152437268666535817360267508040387609918244967936360371 : Int) * 1023636335087 + (1 : Int) * 163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280) * (163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280 : Int) = (-11660976678838786538630768194717164563905208193795858404830670285163092261598234358032431258839288442357974123989414518886158708225712145211692359811053971242931 : Int) * 163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280 * 1023636335087 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) + ((q11EdgeS005G030082P08LogUp - q11EdgeS005G030082P08LogDown) / q11EdgeS005G030082P08LogDown)) = N3.frac (-11660976678838786538630768194717164563905208193795858404830670285163092261598234358032431258839288442357974123989414518886158708225712145211692359811053971242931) (163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G030082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (15552489318158652053426792649889543034335341113171049071407426959344808598452421781731135614456706848545524386368633024465991943698565736555562833965744128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-11660976678838786538630768194717164563905208193795858404830670285163092261598234358032431258839288442357974123989414518886158708225712145211692359811053971242931 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280) * (15552489318158652053426792649889543034335341113171049071407426959344808598452421781731135614456706848545524386368633024465991943698565736555562833965744128000000000000000000000 : Int) = (9668086725288255586682780685188510912487354603101867545415885449676032316713402734442084330426991919667906867351868630106729508348472475579265023810833182895105939057812925629 : Int) * 163079670392775267355740525296505774767712146430844459511001141313219420209308466222005072580645558404204717789608757422624519683556672657744858541884641147617280 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) + ((q11EdgeS005G030082P08LogUp - q11EdgeS005G030082P08LogDown) / q11EdgeS005G030082P08LogDown)) + ((q11EdgeS005G030082P08LogK : Rat) * L2.hi)) = N3.frac (9668086725288255586682780685188510912487354603101867545415885449676032316713402734442084330426991919667906867351868630106729508348472475579265023810833182895105939057812925629) (15552489318158652053426792649889543034335341113171049071407426959344808598452421781731135614456706848545524386368633024465991943698565736555562833965744128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46657467954475956160280377949668629103006023339513147214222280878034425795357265345193406843370120545636573159105899073397975831095697209666688501897232384000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (683503042845 : Int) * 46657467954475956160280377949668629103006023339513147214222280878034425795357265345193406843370120545636573159105899073397975831095697209666688501897232384000000000000000000000 ≤ (29004260175819186610079158432677145205550066276394548550634316922008106339263854584606904696143794543527441626121939199308350169058772930006353110855568005738107068918123575753 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (29004260175819186610079158432677145205550066276394548550634316922008106339263854584606904696143794543527441626121939199308350169058772930006353110855568005738107068918123575753 : Int) * 1099511627776 < ((683503042845 : Int)+1) * 46657467954475956160280377949668629103006023339513147214222280878034425795357265345193406843370120545636573159105899073397975831095697209666688501897232384000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) + ((q11EdgeS005G030082P08LogK : Rat) * L2.lo))) = N3.frac (683503042845) 1099511627776 := root129_rdn_cert (683503042845 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15552489318158652053426792649889543034335341113171049071407426959344808598452421781731135614456706848545524386368633024465991943698565736555562833965744128000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((683503042847 : Int)-1) * 15552489318158652053426792649889543034335341113171049071407426959344808598452421781731135614456706848545524386368633024465991943698565736555562833965744128000000000000000000000 < (9668086725288255586682780685188510912487354603101867545415885449676032316713402734442084330426991919667906867351868630106729508348472475579265023810833182895105939057812925629 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (9668086725288255586682780685188510912487354603101867545415885449676032316713402734442084330426991919667906867351868630106729508348472475579265023810833182895105939057812925629 : Int) * 1099511627776 ≤ (683503042847 : Int) * 15552489318158652053426792649889543034335341113171049071407426959344808598452421781731135614456706848545524386368633024465991943698565736555562833965744128000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) + ((q11EdgeS005G030082P08LogUp - q11EdgeS005G030082P08LogDown) / q11EdgeS005G030082P08LogDown)) + ((q11EdgeS005G030082P08LogK : Rat) * L2.hi))) = N3.frac (683503042847) 1099511627776 := root129_rup_cert (683503042847 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G030082P08LogPositive.lo = N3.frac (683503042845) (1099511627776) := by simp only [q11EdgeS005G030082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G030082P08LogPositive.hi = N3.frac (683503042847) (1099511627776) := by simp only [q11EdgeS005G030082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (683503042845 : Int) * 1099511627776 = (683503042845 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) + ((q11EdgeS005G030082P08LogK : Rat) * L2.lo))) = q11EdgeS005G030082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (683503042847 : Int) * 1099511627776 = (683503042847 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G030082P08LogY * q11EdgeS005G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P08LogY) * q11EdgeS005G030082P08LogP6) / ((1 : Rat) - (q11EdgeS005G030082P08LogY ^ 2))))) + ((q11EdgeS005G030082P08LogUp - q11EdgeS005G030082P08LogDown) / q11EdgeS005G030082P08LogDown)) + ((q11EdgeS005G030082P08LogK : Rat) * L2.hi))) = q11EdgeS005G030082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G030082P08LogValue : QI := ⟨((683503042845 : Rat) / 1099511627776), ((683503042847 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082P08LogValue_exact : logI q11EdgeS005G030082P08LogArgument = q11EdgeS005G030082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P08LogArgument q11EdgeS005G030082P08LogK q11EdgeS005G030082P08LogPositive q11EdgeS005G030082P08LogValue q11EdgeS005G030082P08LogK_exact q11EdgeS005G030082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P08LogArgument = N3.frac (1020730366441953019502524332724393096300829521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (1020730366441953019502524332724393096300829521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P08LogPositive.lo = N3.frac (683503042845) (1099511627776) := by simp only [q11EdgeS005G030082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P08LogPositive.hi = N3.frac (683503042847) (1099511627776) := by simp only [q11EdgeS005G030082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P08LogValue.lo = N3.frac (683503042845) (1099511627776) := by simp only [q11EdgeS005G030082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P08LogValue.hi = N3.frac (683503042847) (1099511627776) := by simp only [q11EdgeS005G030082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (683503042845 : Int) * 1099511627776 = (683503042845 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P08LogPositive.lo = q11EdgeS005G030082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (683503042847 : Int) * 1099511627776 = (683503042847 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P08LogPositive.hi = q11EdgeS005G030082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P08AtanMagnitude : Rat := ((501490284917539400971 : Rat) / 204295268175000000000)
def q11EdgeS005G030082P08AtanReduced : Rat := ((204295268175000000000 : Rat) / 501490284917539400971)
def q11EdgeS005G030082P08AtanRatio : Rat := ((-92899748567539400971 : Rat) / 1207275838010078801942)
def q11EdgeS005G030082P08AtanDown : Rat := ((-42303651971 : Rat) / 549755813888)
def q11EdgeS005G030082P08AtanUp : Rat := ((-84607303941 : Rat) / 1099511627776)
def q11EdgeS005G030082P08AtanIndex : Nat := 2
theorem q11EdgeS005G030082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P08AtanArgument = q11EdgeS005G030082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P08AtanArgument = N3.frac (-501490284917539400971) (204295268175000000000) := by simp only [q11EdgeS005G030082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (204295268175000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-501490284917539400971 : Int) * 1 < (0 : Int) * 204295268175000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P08AtanArgument) = N3.frac (501490284917539400971) (204295268175000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-501490284917539400971) (204295268175000000000))
  have hBridge8 : q11EdgeS005G030082P08AtanMagnitude = N3.frac (501490284917539400971) (204295268175000000000) := by simp only [q11EdgeS005G030082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (204295268175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (204295268175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (501490284917539400971 : Int) * 204295268175000000000 = (501490284917539400971 : Int) * 204295268175000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P08AtanArgument) = q11EdgeS005G030082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P08AtanMagnitude = q11EdgeS005G030082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P08AtanMagnitude = N3.frac (501490284917539400971) (204295268175000000000) := by simp only [q11EdgeS005G030082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (204295268175000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 204295268175000000000 < (501490284917539400971 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (204295268175000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 204295268175000000000 * (501490284917539400971 : Int) = (204295268175000000000 : Int) * 1 * (501490284917539400971 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082P08AtanMagnitude) = N3.frac (204295268175000000000) (501490284917539400971) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082P08AtanReduced = N3.frac (204295268175000000000) (501490284917539400971) := by simp only [q11EdgeS005G030082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (204295268175000000000 : Int) * 501490284917539400971 = (204295268175000000000 : Int) * 501490284917539400971 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082P08AtanMagnitude) = q11EdgeS005G030082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082P08AtanIndex_exact : atIdx q11EdgeS005G030082P08AtanReduced = q11EdgeS005G030082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P08AtanReduced = N3.frac (204295268175000000000) (501490284917539400971) := by simp only [q11EdgeS005G030082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (501490284917539400971 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 501490284917539400971 ≤ (204295268175000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (501490284917539400971 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 501490284917539400971 ≤ (204295268175000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (501490284917539400971 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (204295268175000000000 : Int) * 8 < (5 : Int) * 501490284917539400971 := by decide +kernel
  have hBridge37 : q11EdgeS005G030082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G030082P08AtanIndex]
theorem q11EdgeS005G030082P08AtanRatio_exact : (q11EdgeS005G030082P08AtanReduced - (q11EdgeS005G030082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P08AtanReduced * ((q11EdgeS005G030082P08AtanIndex : Rat) / 4)) = q11EdgeS005G030082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P08AtanReduced = N3.frac (204295268175000000000) (501490284917539400971) := by simp only [q11EdgeS005G030082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G030082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G030082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1002980569835078801942 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((204295268175000000000 : Int) * 2 - (1 : Int) * 501490284917539400971) * (1002980569835078801942 : Int) = (-92899748567539400971 : Int) * 501490284917539400971 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P08AtanReduced - ((q11EdgeS005G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-92899748567539400971) (1002980569835078801942) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (204295268175000000000 : Int) * (1 : Int) * (501490284917539400971 : Int) = (102147634087500000000 : Int) * 501490284917539400971 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P08AtanReduced * ((q11EdgeS005G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (102147634087500000000) (501490284917539400971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 501490284917539400971 + (102147634087500000000 : Int) * 1) * (501490284917539400971 : Int) = (603637919005039400971 : Int) * 1 * 501490284917539400971 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P08AtanReduced * ((q11EdgeS005G030082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (603637919005039400971) (501490284917539400971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1002980569835078801942 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (501490284917539400971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1207275838010078801942 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (603637919005039400971 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-92899748567539400971 : Int) * 501490284917539400971 * (1207275838010078801942 : Int) = (-92899748567539400971 : Int) * 1002980569835078801942 * (603637919005039400971 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P08AtanReduced - ((q11EdgeS005G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P08AtanReduced * ((q11EdgeS005G030082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-92899748567539400971) (1207275838010078801942) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P08AtanRatio = N3.frac (-92899748567539400971) (1207275838010078801942) := by simp only [q11EdgeS005G030082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1207275838010078801942 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1207275838010078801942 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-92899748567539400971 : Int) * 1207275838010078801942 = (-92899748567539400971 : Int) * 1207275838010078801942 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P08AtanReduced - ((q11EdgeS005G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P08AtanReduced * ((q11EdgeS005G030082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P08AtanDown_exact : rdn q11EdgeS005G030082P08AtanRatio = q11EdgeS005G030082P08AtanDown := by
  have hBridge1 : q11EdgeS005G030082P08AtanRatio = N3.frac (-92899748567539400971) (1207275838010078801942) := by simp only [q11EdgeS005G030082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1207275838010078801942 : Nat) := by decide +kernel
  have hInt3 : (-84607303942 : Int) * 1207275838010078801942 ≤ (-92899748567539400971 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-92899748567539400971 : Int) * 1099511627776 < ((-84607303942 : Int)+1) * 1207275838010078801942 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P08AtanRatio) = N3.frac (-84607303942) 1099511627776 := root129_rdn_cert (-84607303942 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-84607303942 : Int) * 549755813888 = (-42303651971 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P08AtanRatio) = q11EdgeS005G030082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P08AtanUp_exact : rup q11EdgeS005G030082P08AtanRatio = q11EdgeS005G030082P08AtanUp := by
  have hBridge1 : q11EdgeS005G030082P08AtanRatio = N3.frac (-92899748567539400971) (1207275838010078801942) := by simp only [q11EdgeS005G030082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1207275838010078801942 : Nat) := by decide +kernel
  have hInt3 : ((-84607303941 : Int)-1) * 1207275838010078801942 < (-92899748567539400971 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-92899748567539400971 : Int) * 1099511627776 ≤ (-84607303941 : Int) * 1207275838010078801942 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P08AtanRatio) = N3.frac (-84607303941) 1099511627776 := root129_rup_cert (-84607303941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P08AtanUp = N3.frac (-84607303941) (1099511627776) := by simp only [q11EdgeS005G030082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-84607303941 : Int) * 1099511627776 = (-84607303941 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P08AtanRatio) = q11EdgeS005G030082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P08AtanH0 : Rat := ((1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251 : Rat) / (495 * 2 ^ 390))
def q11EdgeS005G030082P08AtanH1 : Rat := ((1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669 : Rat) / (495 * 2 ^ 312))
def q11EdgeS005G030082P08AtanH2 : Rat := ((2721584948480674487867398201404415048459062880578525295743108023965031131 : Rat) / (495 * 2 ^ 234))
def q11EdgeS005G030082P08AtanH3 : Rat := ((9001595920114280032830481089211358297042041560559 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G030082P08AtanH4 : Rat := ((3308439613209478800778415 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G030082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P08AtanP1 : Rat := ((1789598970083492184841 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G030082P08AtanP2 : Rat := ((3202664473723895955995977372469523710195281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G030082P08AtanP3 : Rat := ((5731485043699273721461425938671434533190732354711426517457935321 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G030082P08AtanP4 : Rat := ((10257059731253159450357401478547393732143552777549034718141133668798606219263154668961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G030082P08AtanP5 : Rat := ((18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G030082P08AtanP6 : Rat := ((32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G030082P08AtanH6_exact : hsum (-q11EdgeS005G030082P08AtanDown ^ 2) 6 0 = q11EdgeS005G030082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge8 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (-1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P08AtanH5_exact : hsum (-q11EdgeS005G030082P08AtanDown ^ 2) 5 1 = q11EdgeS005G030082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge8 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (-1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1789598970083492184841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH6)) = q11EdgeS005G030082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P08AtanDown ^ 2) 5 0 q11EdgeS005G030082P08AtanH6 q11EdgeS005G030082P08AtanH5 q11EdgeS005G030082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d7e7c825f0b50923 : q11EdgeS005G030082P08AtanH4 = N3.frac (3308439613209478800778415) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanH4_exact : hsum (-q11EdgeS005G030082P08AtanDown ^ 2) 4 2 = q11EdgeS005G030082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge8 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (-1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P08AtanH4 = N3.frac (3308439613209478800778415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d7e7c825f0b50923
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1789598970083492184841 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1789598970083492184841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH5) = N3.frac (-1789598970083492184841) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1789598970083492184841 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308439613209478800778415 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH5)) = N3.frac (3308439613209478800778415) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308439613209478800778415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308439613209478800778415 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH5)) = q11EdgeS005G030082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P08AtanDown ^ 2) 4 1 q11EdgeS005G030082P08AtanH5 q11EdgeS005G030082P08AtanH4 q11EdgeS005G030082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8877559c6f349549 : q11EdgeS005G030082P08AtanH3 = N3.frac (9001595920114280032830481089211358297042041560559) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanH3_exact : hsum (-q11EdgeS005G030082P08AtanDown ^ 2) 3 3 = q11EdgeS005G030082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge8 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (-1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P08AtanH3 = N3.frac (9001595920114280032830481089211358297042041560559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8877559c6f349549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P08AtanH4 = N3.frac (3308439613209478800778415) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d7e7c825f0b50923
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1789598970083492184841 : Int) * (3308439613209478800778415 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5920780124383110507831259031520412439863007015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH4) = N3.frac (-5920780124383110507831259031520412439863007015) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5920780124383110507831259031520412439863007015 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001595920114280032830481089211358297042041560559 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH4)) = N3.frac (9001595920114280032830481089211358297042041560559) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001595920114280032830481089211358297042041560559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001595920114280032830481089211358297042041560559 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH4)) = q11EdgeS005G030082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P08AtanDown ^ 2) 3 2 q11EdgeS005G030082P08AtanH4 q11EdgeS005G030082P08AtanH3 q11EdgeS005G030082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f3eea51bb738613 : q11EdgeS005G030082P08AtanH2 = N3.frac (2721584948480674487867398201404415048459062880578525295743108023965031131) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanH2_exact : hsum (-q11EdgeS005G030082P08AtanDown ^ 2) 2 4 = q11EdgeS005G030082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge8 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (-1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P08AtanH2 = N3.frac (2721584948480674487867398201404415048459062880578525295743108023965031131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f3eea51bb738613
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P08AtanH3 = N3.frac (9001595920114280032830481089211358297042041560559) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8877559c6f349549
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1789598970083492184841 : Int) * (9001595920114280032830481089211358297042041560559 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2301320969677754391353024011457406142315254480189556020250313731898017 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH3) = N3.frac (-2301320969677754391353024011457406142315254480189556020250313731898017) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2301320969677754391353024011457406142315254480189556020250313731898017 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2721584948480674487867398201404415048459062880578525295743108023965031131 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH3)) = N3.frac (2721584948480674487867398201404415048459062880578525295743108023965031131) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2721584948480674487867398201404415048459062880578525295743108023965031131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2721584948480674487867398201404415048459062880578525295743108023965031131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH3)) = q11EdgeS005G030082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P08AtanDown ^ 2) 2 3 q11EdgeS005G030082P08AtanH3 q11EdgeS005G030082P08AtanH2 q11EdgeS005G030082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dcc20899c23b8360 : q11EdgeS005G030082P08AtanH1 = N3.frac (1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanH1_exact : hsum (-q11EdgeS005G030082P08AtanDown ^ 2) 1 5 = q11EdgeS005G030082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge8 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (-1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P08AtanH1 = N3.frac (1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcc20899c23b8360
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P08AtanH2 = N3.frac (2721584948480674487867398201404415048459062880578525295743108023965031131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f3eea51bb738613
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1789598970083492184841 : Int) * (2721584948480674487867398201404415048459062880578525295743108023965031131 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-4870545620795749201971805254270571546704247385267987923627715647293932793644253706909771285171 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH2) = N3.frac (-4870545620795749201971805254270571546704247385267987923627715647293932793644253706909771285171) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-4870545620795749201971805254270571546704247385267987923627715647293932793644253706909771285171 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH2)) = N3.frac (1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH2)) = q11EdgeS005G030082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P08AtanDown ^ 2) 1 4 q11EdgeS005G030082P08AtanH2 q11EdgeS005G030082P08AtanH1 q11EdgeS005G030082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dbd180dcaaec4640 : q11EdgeS005G030082P08AtanH0 = N3.frac (1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanH0_exact : hsum (-q11EdgeS005G030082P08AtanDown ^ 2) 0 6 = q11EdgeS005G030082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge8 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (-1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P08AtanH0 = N3.frac (1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dbd180dcaaec4640
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P08AtanH1 = N3.frac (1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dcc20899c23b8360
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1789598970083492184841 : Int) * (1371839848625103327341694528800323564818320151789918367706301445644371124838409225800077511310669 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2455043180218978736967925953514831276030348993827900797927637370991513076808763915236527689498636370097407644323368629 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH1) = N3.frac (-2455043180218978736967925953514831276030348993827900797927637370991513076808763915236527689498636370097407644323368629) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2455043180218978736967925953514831276030348993827900797927637370991513076808763915236527689498636370097407644323368629 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH1)) = N3.frac (1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P08AtanDown ^ 2)) * q11EdgeS005G030082P08AtanH1)) = q11EdgeS005G030082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P08AtanDown ^ 2) 0 5 q11EdgeS005G030082P08AtanH1 q11EdgeS005G030082P08AtanH0 q11EdgeS005G030082P08AtanH1_exact hBridge33
theorem q11EdgeS005G030082P08AtanP0_exact : (q11EdgeS005G030082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce39c96bb3421597 : q11EdgeS005G030082P08AtanP1 = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanP1_exact : (q11EdgeS005G030082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P08AtanP1 = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce39c96bb3421597
  have hBridge2 : q11EdgeS005G030082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge10 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1789598970083492184841 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P08AtanP0 * (q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1789598970083492184841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1789598970083492184841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P08AtanP0 * (q11EdgeS005G030082P08AtanDown ^ 2)) = q11EdgeS005G030082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08AtanDown ^ 2) 0 q11EdgeS005G030082P08AtanP0 q11EdgeS005G030082P08AtanP1 q11EdgeS005G030082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_528ea9e6a028fd97 : q11EdgeS005G030082P08AtanP2 = N3.frac (3202664473723895955995977372469523710195281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanP2_exact : (q11EdgeS005G030082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P08AtanP2 = N3.frac (3202664473723895955995977372469523710195281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_528ea9e6a028fd97
  have hBridge2 : q11EdgeS005G030082P08AtanP1 = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce39c96bb3421597
  have hBridge3 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge10 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1789598970083492184841 : Int) * (1789598970083492184841 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3202664473723895955995977372469523710195281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P08AtanP1 * (q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (3202664473723895955995977372469523710195281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3202664473723895955995977372469523710195281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3202664473723895955995977372469523710195281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P08AtanP1 * (q11EdgeS005G030082P08AtanDown ^ 2)) = q11EdgeS005G030082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08AtanDown ^ 2) 1 q11EdgeS005G030082P08AtanP1 q11EdgeS005G030082P08AtanP2 q11EdgeS005G030082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8319d5c6fd40a854 : q11EdgeS005G030082P08AtanP3 = N3.frac (5731485043699273721461425938671434533190732354711426517457935321) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanP3_exact : (q11EdgeS005G030082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P08AtanP3 = N3.frac (5731485043699273721461425938671434533190732354711426517457935321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8319d5c6fd40a854
  have hBridge2 : q11EdgeS005G030082P08AtanP2 = N3.frac (3202664473723895955995977372469523710195281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_528ea9e6a028fd97
  have hBridge3 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge10 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3202664473723895955995977372469523710195281 : Int) * (1789598970083492184841 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5731485043699273721461425938671434533190732354711426517457935321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P08AtanP2 * (q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (5731485043699273721461425938671434533190732354711426517457935321) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5731485043699273721461425938671434533190732354711426517457935321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5731485043699273721461425938671434533190732354711426517457935321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P08AtanP2 * (q11EdgeS005G030082P08AtanDown ^ 2)) = q11EdgeS005G030082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08AtanDown ^ 2) 2 q11EdgeS005G030082P08AtanP2 q11EdgeS005G030082P08AtanP3 q11EdgeS005G030082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92b5c03ad6da1b6a : q11EdgeS005G030082P08AtanP4 = N3.frac (10257059731253159450357401478547393732143552777549034718141133668798606219263154668961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanP4_exact : (q11EdgeS005G030082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P08AtanP4 = N3.frac (10257059731253159450357401478547393732143552777549034718141133668798606219263154668961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92b5c03ad6da1b6a
  have hBridge2 : q11EdgeS005G030082P08AtanP3 = N3.frac (5731485043699273721461425938671434533190732354711426517457935321) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8319d5c6fd40a854
  have hBridge3 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge10 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5731485043699273721461425938671434533190732354711426517457935321 : Int) * (1789598970083492184841 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10257059731253159450357401478547393732143552777549034718141133668798606219263154668961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P08AtanP3 * (q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (10257059731253159450357401478547393732143552777549034718141133668798606219263154668961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10257059731253159450357401478547393732143552777549034718141133668798606219263154668961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10257059731253159450357401478547393732143552777549034718141133668798606219263154668961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P08AtanP3 * (q11EdgeS005G030082P08AtanDown ^ 2)) = q11EdgeS005G030082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08AtanDown ^ 2) 3 q11EdgeS005G030082P08AtanP3 q11EdgeS005G030082P08AtanP4 q11EdgeS005G030082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_976f7bbe7685623d : q11EdgeS005G030082P08AtanP5 = N3.frac (18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanP5_exact : (q11EdgeS005G030082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P08AtanP5 = N3.frac (18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_976f7bbe7685623d
  have hBridge2 : q11EdgeS005G030082P08AtanP4 = N3.frac (10257059731253159450357401478547393732143552777549034718141133668798606219263154668961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_92b5c03ad6da1b6a
  have hBridge3 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge10 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10257059731253159450357401478547393732143552777549034718141133668798606219263154668961 : Int) * (1789598970083492184841 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P08AtanP4 * (q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P08AtanP4 * (q11EdgeS005G030082P08AtanDown ^ 2)) = q11EdgeS005G030082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08AtanDown ^ 2) 4 q11EdgeS005G030082P08AtanP4 q11EdgeS005G030082P08AtanP5 q11EdgeS005G030082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2f03b38eb3a9394b : q11EdgeS005G030082P08AtanP6 = N3.frac (32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanP6_exact : (q11EdgeS005G030082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P08AtanP6 = N3.frac (32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2f03b38eb3a9394b
  have hBridge2 : q11EdgeS005G030082P08AtanP5 = N3.frac (18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_976f7bbe7685623d
  have hBridge3 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42303651971 : Int) * (-42303651971 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1789598970083492184841 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P08AtanDown ^ 2) = (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanDown) := pow_two q11EdgeS005G030082P08AtanDown
  have hBridge10 : (q11EdgeS005G030082P08AtanDown ^ 2) = N3.frac (1789598970083492184841) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18356023531135515288612338391279379046987883636505326007729176089942472695629557459385188054611663977420201 : Int) * (1789598970083492184841 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P08AtanP5 * (q11EdgeS005G030082P08AtanDown ^ 2)) = N3.frac (32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P08AtanP5 * (q11EdgeS005G030082P08AtanDown ^ 2)) = q11EdgeS005G030082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P08AtanDown ^ 2) 5 q11EdgeS005G030082P08AtanP5 q11EdgeS005G030082P08AtanP6 q11EdgeS005G030082P08AtanP5_exact hBridge19
def q11EdgeS005G030082P08AtanSeries : QI := ⟨((-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357 : Rat) / (6435 * 2 ^ 507)), ((-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS005G030082P08AtanShifted : QI := ⟨((99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227 : Rat) / (613689422607421875 * 2 ^ 507)), ((19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS005G030082P08AtanPositive : QI := ⟨((60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479 : Rat) / (122737884521484375 * 2 ^ 507)), ((304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS005G030082P08AtanValue : QI := ⟨((-1301763788941 : Rat) / 1099511627776), ((-1301763788939 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_97ba0dfe7140be50 : q11EdgeS005G030082P08AtanSeries.lo = N3.frac (-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a0c1e6f50520706 : q11EdgeS005G030082P08AtanSeries.hi = N3.frac (-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanSeries_exact : atser q11EdgeS005G030082P08AtanRatio = q11EdgeS005G030082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P08AtanRatio q11EdgeS005G030082P08AtanDown q11EdgeS005G030082P08AtanUp q11EdgeS005G030082P08AtanH0 q11EdgeS005G030082P08AtanP6 q11EdgeS005G030082P08AtanSeries
    q11EdgeS005G030082P08AtanDown_exact q11EdgeS005G030082P08AtanUp_exact q11EdgeS005G030082P08AtanH0_exact q11EdgeS005G030082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P08AtanDown = N3.frac (-42303651971) (549755813888) := by simp only [q11EdgeS005G030082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P08AtanUp = N3.frac (-84607303941) (1099511627776) := by simp only [q11EdgeS005G030082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P08AtanH0 = N3.frac (1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dbd180dcaaec4640
  have hBridge7 : q11EdgeS005G030082P08AtanP6 = N3.frac (32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2f03b38eb3a9394b
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-42303651971 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-42303651971 : Int) * (1245800513121558122708032064419034854068895791094517449642674297675512952644222868254367427265255491130656567088596562251 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-52701911332387613640288700499491502774249340802729187355870211798571754237563808402392143943788024597187972702841601692293340346721 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanH0) = N3.frac (-52701911332387613640288700499491502774249340802729187355870211798571754237563808402392143943788024597187972702841601692293340346721) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G030082P08AtanDown) = N3.frac (42303651971) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42303651971) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42303651971 : Int) * (32849920806148465600527205475421636544087036656232600627812847503827965460121894102231647920051356075250477218070318672219373041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1389671617058216445720368414549442506844313196637983504983230803724434341082005487338125128031658599853992674884911033314631183290283913811 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G030082P08AtanDown) * q11EdgeS005G030082P08AtanP6) = N3.frac (1389671617058216445720368414549442506844313196637983504983230803724434341082005487338125128031658599853992674884911033314631183290283913811) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1389671617058216445720368414549442506844313196637983504983230803724434341082005487338125128031658599853992674884911033314631183290283913811 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1389671617058216445720368414549442506844313196637983504983230803724434341082005487338125128031658599853992674884911033314631183290283913811 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G030082P08AtanDown) * q11EdgeS005G030082P08AtanP6) / (13 : Rat)) = N3.frac (1389671617058216445720368414549442506844313196637983504983230803724434341082005487338125128031658599853992674884911033314631183290283913811) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-52701911332387613640288700499491502774249340802729187355870211798571754237563808402392143943788024597187972702841601692293340346721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1389671617058216445720368414549442506844313196637983504983230803724434341082005487338125128031658599853992674884911033314631183290283913811 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanH0) - (((-q11EdgeS005G030082P08AtanDown) * q11EdgeS005G030082P08AtanP6) / (13 : Rat))) = N3.frac (-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-52701911332387613640288700499491502774249340802729187355870211798571754237563808402392143943788024597187972702841601692293340346721 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1389671617058216445720368414549442506844313196637983504983230803724434341082005487338125128031658599853992674884911033314631183290283913811 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-207066279396482992380465975197209439979696486642219587787903424579161428174306882942226841946763517133879807618830239811124505951693821942340588500667822467 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanH0) + (((-q11EdgeS005G030082P08AtanDown) * q11EdgeS005G030082P08AtanP6) / (13 : Rat))) = N3.frac (-207066279396482992380465975197209439979696486642219587787903424579161428174306882942226841946763517133879807618830239811124505951693821942340588500667822467) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-84607303941 : Int) * 549755813888 - (-42303651971 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G030082P08AtanUp - q11EdgeS005G030082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-207066279396482992380465975197209439979696486642219587787903424579161428174306882942226841946763517133879807618830239811124505951693821942340588500667822467 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanH0) + (((-q11EdgeS005G030082P08AtanDown) * q11EdgeS005G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P08AtanUp - q11EdgeS005G030082P08AtanDown)) = N3.frac (-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G030082P08AtanSeries.lo = N3.frac (-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97ba0dfe7140be50
  have hBridge53 : q11EdgeS005G030082P08AtanSeries.hi = N3.frac (-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a0c1e6f50520706
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanH0) - (((-q11EdgeS005G030082P08AtanDown) * q11EdgeS005G030082P08AtanP6) / (13 : Rat))) = q11EdgeS005G030082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G030082P08AtanDown * q11EdgeS005G030082P08AtanH0) + (((-q11EdgeS005G030082P08AtanDown) * q11EdgeS005G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P08AtanUp - q11EdgeS005G030082P08AtanDown)) = q11EdgeS005G030082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dc46c9e494088e61 : q11EdgeS005G030082P08AtanShifted.lo = N3.frac (99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0f7066545b75eea : q11EdgeS005G030082P08AtanShifted.hi = N3.frac (19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanShifted_exact : atanS q11EdgeS005G030082P08AtanReduced = q11EdgeS005G030082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P08AtanReduced q11EdgeS005G030082P08AtanRatio q11EdgeS005G030082P08AtanIndex q11EdgeS005G030082P08AtanSeries q11EdgeS005G030082P08AtanShifted
    q11EdgeS005G030082P08AtanIndex_exact q11EdgeS005G030082P08AtanRatio_exact q11EdgeS005G030082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P08AtanSeries.lo = N3.frac (-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97ba0dfe7140be50
  have hBridge9 : q11EdgeS005G030082P08AtanSeries.hi = N3.frac (-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a0c1e6f50520706
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-207066279396484368155366862831490703144426890590301363657968096182831361572802570132224513132195981877756558960844095263872642013616803427212045881742495357 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G030082P08AtanSeries.lo) = N3.frac (99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-207066279394030788776793683936352435808099925951607743421686494726161101631925380605885876155079658518985572897832499784053430314690378616718491318545510787 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G030082P08AtanSeries.hi) = N3.frac (19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P08AtanShifted.lo = N3.frac (99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc46c9e494088e61
  have hBridge21 : q11EdgeS005G030082P08AtanShifted.hi = N3.frac (19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0f7066545b75eea
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G030082P08AtanSeries.lo) = q11EdgeS005G030082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G030082P08AtanSeries.hi) = q11EdgeS005G030082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_000ca02232581ba5 : q11EdgeS005G030082P08AtanPositive.lo = N3.frac (60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f0689f3bad8a0fe : q11EdgeS005G030082P08AtanPositive.hi = N3.frac (304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P08AtanPositive_exact : atanP q11EdgeS005G030082P08AtanMagnitude = q11EdgeS005G030082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P08AtanMagnitude q11EdgeS005G030082P08AtanReduced q11EdgeS005G030082P08AtanShifted q11EdgeS005G030082P08AtanPositive
    q11EdgeS005G030082P08AtanReduced_exact q11EdgeS005G030082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P08AtanMagnitude = N3.frac (501490284917539400971) (204295268175000000000) := by simp only [q11EdgeS005G030082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (204295268175000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 204295268175000000000 < (501490284917539400971 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082P08AtanShifted.lo = N3.frac (99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dc46c9e494088e61
  have hBridge24 : q11EdgeS005G030082P08AtanShifted.hi = N3.frac (19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0f7066545b75eea
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) - (19894268667648841735960819090743378551297163850808347726747603795856490775932684475783331964799577767981078313175239165422450545382983339780247026453918352105783517954249 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P08AtanShifted.hi) = N3.frac (60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (99471343338010217115886038462993267433016711747463619631779228660111024098066400612214765019754903524950897282900179189693386183821367591370409838435983185609201170398227 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P08AtanShifted.lo) = N3.frac (304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082P08AtanPositive.lo = N3.frac (60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_000ca02232581ba5
  have hBridge46 : q11EdgeS005G030082P08AtanPositive.hi = N3.frac (304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f0689f3bad8a0fe
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P08AtanShifted.hi) = q11EdgeS005G030082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P08AtanShifted.lo) = q11EdgeS005G030082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082P08AtanValue_exact : atanI q11EdgeS005G030082P08AtanArgument = q11EdgeS005G030082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P08AtanArgument q11EdgeS005G030082P08AtanMagnitude q11EdgeS005G030082P08AtanPositive q11EdgeS005G030082P08AtanValue
    q11EdgeS005G030082P08AtanMagnitude_exact q11EdgeS005G030082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P08AtanArgument = N3.frac (-501490284917539400971) (204295268175000000000) := by simp only [q11EdgeS005G030082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (204295268175000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-501490284917539400971 : Int) * 1 < (0 : Int) * 204295268175000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P08AtanPositive.lo = N3.frac (60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_000ca02232581ba5
  have hBridge10 : q11EdgeS005G030082P08AtanPositive.hi = N3.frac (304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f0689f3bad8a0fe
  have hBridge11 : (-q11EdgeS005G030082P08AtanPositive.hi) = N3.frac (-304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253) (((613689422607421875 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-1301763788941 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (-304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133247692030550623078469566322204820494945148056224424720023762999359121379732919887915733379728614607432937007489207514064398715564766534771591279591197631748742863388672 rfl
  have hInt14 : (-304430947720522444192126893453715356175326007262000773500781835220236040649873036511922914966458329492436018116309210995673174586320147948292133193776099123063519802934253 : Int) * 1099511627776 < ((-1301763788941 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123884492561877025035969834301398701776955383758803919033943277451063498003373534710153639717405092073059687655118813200587860145186850949336917937176802368251257136611327 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P08AtanPositive.hi)) = N3.frac (-1301763788941) 1099511627776 := root129_rdn_cert (-1301763788941 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P08AtanPositive.lo) = N3.frac (-60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479) (((122737884521484375 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((-1301763788939 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (-60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26678390836223379857558945951025448115506671817852854855123102241693997818443437754362669922190486714758610576536397434168021601605417547845838572543498063719287589175295 rfl
  have hInt19 : (-60886189544057690525384635108005918522256940550460927377492708448397893829901235908593781413059962380898235393569505164970368983982711747437609321127746492144652167495479 : Int) * 1099511627776 ≤ (-1301763788939 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24748046082262149765328934173695256338873434545152813895670305848390526058177853165251204697236254621339914355985206708762430170544905948975863270810101936280712410824704 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P08AtanPositive.lo)) = N3.frac (-1301763788939) 1099511627776 := root129_rup_cert (-1301763788939 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P08AtanValue.lo = N3.frac (-1301763788941) (1099511627776) := by simp only [q11EdgeS005G030082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P08AtanValue.hi = N3.frac (-1301763788939) (1099511627776) := by simp only [q11EdgeS005G030082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1301763788941 : Int) * 1099511627776 = (-1301763788941 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P08AtanPositive.hi)) = q11EdgeS005G030082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1301763788939 : Int) * 1099511627776 = (-1301763788939 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P08AtanPositive.lo)) = q11EdgeS005G030082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P08 : EV := ⟨⟨((287433510071 : Rat) / 1099511627776), ((287433510075 : Rat) / 1099511627776)⟩, ⟨((683503042845 : Rat) / 2199023255552), ((683503042847 : Rat) / 2199023255552)⟩, ⟨((-1301763788941 : Rat) / 1099511627776), ((-1301763788939 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082P08AtU_exact : edge q11EdgeS005G030082P08U q11EdgeS005G030082Y = q11EdgeS005G030082P08 := by
  refine q11Edge082_exact q11EdgeS005G030082P08U q11EdgeS005G030082Y q11EdgeS005G030082P08LogArgument q11EdgeS005G030082P08AtanArgument q11EdgeS005G030082P08LogValue q11EdgeS005G030082P08AtanValue q11EdgeS005G030082P08
    q11EdgeS005G030082P08LogArgument_exact q11EdgeS005G030082P08AtanArgument_exact q11EdgeS005G030082P08LogValue_exact q11EdgeS005G030082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P08U = N3.frac (-29587926810134824657289) (23413567211923171445000) := by simp only [q11EdgeS005G030082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-29587926810134824657289 : Int) * 1 < (0 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P08LogValue.lo = N3.frac (683503042845) (1099511627776) := by simp only [q11EdgeS005G030082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P08LogValue.hi = N3.frac (683503042847) (1099511627776) := by simp only [q11EdgeS005G030082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (683503042845 : Int) * (2199023255552 : Int) = (683503042845 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.lo) = N3.frac (683503042845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (683503042847 : Int) * (2199023255552 : Int) = (683503042847 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.hi) = N3.frac (683503042847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P08AtanValue.lo = N3.frac (-1301763788941) (1099511627776) := by simp only [q11EdgeS005G030082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P08AtanValue.hi = N3.frac (-1301763788939) (1099511627776) := by simp only [q11EdgeS005G030082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((683503042847 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1515520212705 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1515520212705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-29587926810134824657289 : Int) * (-1515520212705 : Int) * (10297395758889771276377708822528000 : Int) = (8968220226559100322868500801731349 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.hi) - (1 : Rat))) = N3.frac (8968220226559100322868500801731349) (10297395758889771276377708822528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-1301763788941 : Int) * (80448404366326338096700850176 : Int) = (-49033458623031674877836953125 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P08AtanValue.lo) = N3.frac (-49033458623031674877836953125) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10297395758889771276377708822528000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((8968220226559100322868500801731349 : Int) * 80448404366326338096700850176 + (-49033458623031674877836953125 : Int) * 10297395758889771276377708822528000) * (10297395758889771276377708822528000 : Int) = (2691937522811045938505370801731349 : Int) * 10297395758889771276377708822528000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P08AtanValue.lo)) = N3.frac (2691937522811045938505370801731349) (10297395758889771276377708822528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((683503042845 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1515520212707 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1515520212707) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-29587926810134824657289 : Int) * (-1515520212707 : Int) * (51486978794448856381888544112640000 : Int) = (44841101132854677467962773657971323 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.lo) - (1 : Rat))) = N3.frac (44841101132854677467962773657971323) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-1301763788939 : Int) * (80448404366326338096700850176 : Int) = (-49033458622956340997697421875 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P08AtanValue.hi) = N3.frac (-49033458622956340997697421875) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((44841101132854677467962773657971323 : Int) * 80448404366326338096700850176 + (-49033458622956340997697421875 : Int) * 51486978794448856381888544112640000) * (51486978794448856381888544112640000 : Int) = (13459687614162619229436423657971323 : Int) * 51486978794448856381888544112640000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P08AtanValue.hi)) = N3.frac (13459687614162619229436423657971323) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10297395758889771276377708822528000 : Nat) := by decide +kernel
  have hInt79 : (287433510071 : Int) * 10297395758889771276377708822528000 ≤ (2691937522811045938505370801731349 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2691937522811045938505370801731349 : Int) * 1099511627776 < ((287433510071 : Int)+1) * 10297395758889771276377708822528000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P08AtanValue.lo))) = N3.frac (287433510071) 1099511627776 := root129_rdn_cert (287433510071 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (51486978794448856381888544112640000 : Nat) := by decide +kernel
  have hInt83 : ((287433510075 : Int)-1) * 51486978794448856381888544112640000 < (13459687614162619229436423657971323 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (13459687614162619229436423657971323 : Int) * 1099511627776 ≤ (287433510075 : Int) * 51486978794448856381888544112640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P08AtanValue.hi))) = N3.frac (287433510075) 1099511627776 := root129_rup_cert (287433510075 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P08.g.lo = N3.frac (287433510071) (1099511627776) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (287433510071 : Int) * 1099511627776 = (287433510071 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P08AtanValue.lo))) = q11EdgeS005G030082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P08.g.hi = N3.frac (287433510075) (1099511627776) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (287433510075 : Int) * 1099511627776 = (287433510075 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P08AtanValue.hi))) = q11EdgeS005G030082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P08.l.lo = N3.frac (683503042845) (2199023255552) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (683503042845 : Int) * 2199023255552 = (683503042845 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.lo) = q11EdgeS005G030082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P08.l.hi = N3.frac (683503042847) (2199023255552) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (683503042847 : Int) * 2199023255552 = (683503042847 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P08LogValue.hi) = q11EdgeS005G030082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P08.a.lo = N3.frac (-1301763788941) (1099511627776) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1301763788941 : Int) * 1099511627776 = (-1301763788941 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P08AtanValue.lo = q11EdgeS005G030082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P08.a.hi = N3.frac (-1301763788939) (1099511627776) := by simp only [q11EdgeS005G030082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1301763788939 : Int) * 1099511627776 = (-1301763788939 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P08AtanValue.hi = q11EdgeS005G030082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P08_exact : edge (q11EdgeS005G030082X - pinnedEdge 8) q11EdgeS005G030082Y = q11EdgeS005G030082P08 := by
  rw [q11EdgeS005G030082P08U_exact]
  exact q11EdgeS005G030082P08AtU_exact

end Li2Lean.P0.Q11Data
end
