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

def q11EdgeS005G030082F01U : Rat := ((34799383022653896816461 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082F01LogArgument : Rat := ((1356282012277430143248618753096861830720564521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082F01AtanArgument : Rat := ((34799383022653896816461 : Rat) / 12053420822325000000000)
theorem q11EdgeS005G030082F01U_exact : q11EdgeS005G030082X + frequencyEdge 1 = q11EdgeS005G030082F01U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 2 + (3 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (34799383022653896816461 : Int) * 23413567211923171445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X + frequencyEdge 1) = N3.frac (34799383022653896816461) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082F01U = N3.frac (34799383022653896816461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34799383022653896816461 : Int) * 23413567211923171445000 = (34799383022653896816461 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X + frequencyEdge 1) = q11EdgeS005G030082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082F01LogArgument_exact : q11EdgeS005G030082F01U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082F01LogArgument := by
  have hBridge1 : q11EdgeS005G030082F01U = N3.frac (34799383022653896816461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34799383022653896816461 : Int) * (34799383022653896816461 : Int) * (548195129587243791871419225306863388025000000 : Int) = (1210997058757372264030213128096861830720564521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F01U * q11EdgeS005G030082F01U) = N3.frac (1210997058757372264030213128096861830720564521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01U ^ 2) = (q11EdgeS005G030082F01U * q11EdgeS005G030082F01U) := pow_two q11EdgeS005G030082F01U
  have hBridge8 : (q11EdgeS005G030082F01U ^ 2) = N3.frac (1210997058757372264030213128096861830720564521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1210997058757372264030213128096861830720564521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (1356282012277430143248618753096861830720564521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082F01U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (1356282012277430143248618753096861830720564521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082F01LogArgument = N3.frac (1356282012277430143248618753096861830720564521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1356282012277430143248618753096861830720564521 : Int) * 548195129587243791871419225306863388025000000 = (1356282012277430143248618753096861830720564521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082F01U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082F01AtanArgument_exact : q11EdgeS005G030082F01U / q11EdgeS005G030082Y = q11EdgeS005G030082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G030082F01U = N3.frac (34799383022653896816461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (34799383022653896816461 : Int) * 4682713442384634289 * (12053420822325000000000 : Int) = (34799383022653896816461 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F01U / q11EdgeS005G030082Y) = N3.frac (34799383022653896816461) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082F01AtanArgument = N3.frac (34799383022653896816461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34799383022653896816461 : Int) * 12053420822325000000000 = (34799383022653896816461 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F01U / q11EdgeS005G030082Y) = q11EdgeS005G030082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082F01LogK : Int := 1
def q11EdgeS005G030082F01LogDown : Rat := ((1360143279789 : Rat) / 1099511627776)
def q11EdgeS005G030082F01LogUp : Rat := ((680071639895 : Rat) / 549755813888)
def q11EdgeS005G030082F01LogY : Rat := ((260631652013 : Rat) / 2459654907565)
theorem q11EdgeS005G030082F01LogK_exact : logRed q11EdgeS005G030082F01LogArgument = q11EdgeS005G030082F01LogK := by
  have hBridge1 : q11EdgeS005G030082F01LogArgument = N3.frac (1356282012277430143248618753096861830720564521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-114157823921030082816319252537465770710182119 : Int) * 1356282012277430143248618753096861830720564521 + (282436298296565616700697862998850113186374816 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082F01LogArgument.num = (1356282012277430143248618753096861830720564521 : Int) ∧ q11EdgeS005G030082F01LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (-114157823921030082816319252537465770710182119) (282436298296565616700697862998850113186374816) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1356282012277430143248618753096861830720564521 := by decide +kernel
  have hInt6 : (1356282012277430143248618753096861830720564521 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1356282012277430143248618753096861830720564521 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1356282012277430143248618753096861830720564521 : Int) * 1 * (1096390259174487583742838450613726776050000000 : Int) = (1356282012277430143248618753096861830720564521 : Int) * 548195129587243791871419225306863388025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F01LogArgument / pow2z (1 : Int)) = N3.frac (1356282012277430143248618753096861830720564521) (1096390259174487583742838450613726776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1356282012277430143248618753096861830720564521 : Int) * 3 ≤ (4 : Int) * 1096390259174487583742838450613726776050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082F01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1096390259174487583742838450613726776050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1096390259174487583742838450613726776050000000 ≤ (1356282012277430143248618753096861830720564521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082F01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 148 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082F01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1356282012277430143248618753096861830720564521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082F01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G030082F01LogDown_exact : rdn (q11EdgeS005G030082F01LogArgument / pow2z q11EdgeS005G030082F01LogK) = q11EdgeS005G030082F01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G030082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogArgument = N3.frac (1356282012277430143248618753096861830720564521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1096390259174487583742838450613726776050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1356282012277430143248618753096861830720564521 : Int) * 1 * (1096390259174487583742838450613726776050000000 : Int) = (1356282012277430143248618753096861830720564521 : Int) * 548195129587243791871419225306863388025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F01LogArgument / pow2z q11EdgeS005G030082F01LogK) = N3.frac (1356282012277430143248618753096861830720564521) (1096390259174487583742838450613726776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1096390259174487583742838450613726776050000000 : Nat) := by decide +kernel
  have hInt17 : (1360143279789 : Int) * 1096390259174487583742838450613726776050000000 ≤ (1356282012277430143248618753096861830720564521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1356282012277430143248618753096861830720564521 : Int) * 1099511627776 < ((1360143279789 : Int)+1) * 1096390259174487583742838450613726776050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082F01LogArgument / pow2z q11EdgeS005G030082F01LogK)) = N3.frac (1360143279789) 1099511627776 := root129_rdn_cert (1360143279789 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082F01LogDown = N3.frac (1360143279789) (1099511627776) := by simp only [q11EdgeS005G030082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1360143279789 : Int) * 1099511627776 = (1360143279789 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082F01LogArgument / pow2z q11EdgeS005G030082F01LogK)) = q11EdgeS005G030082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082F01LogUp_exact : rup (q11EdgeS005G030082F01LogArgument / pow2z q11EdgeS005G030082F01LogK) = q11EdgeS005G030082F01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082F01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G030082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G030082F01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogArgument = N3.frac (1356282012277430143248618753096861830720564521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1096390259174487583742838450613726776050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1356282012277430143248618753096861830720564521 : Int) * 1 * (1096390259174487583742838450613726776050000000 : Int) = (1356282012277430143248618753096861830720564521 : Int) * 548195129587243791871419225306863388025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F01LogArgument / pow2z q11EdgeS005G030082F01LogK) = N3.frac (1356282012277430143248618753096861830720564521) (1096390259174487583742838450613726776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1096390259174487583742838450613726776050000000 : Nat) := by decide +kernel
  have hInt17 : ((1360143279790 : Int)-1) * 1096390259174487583742838450613726776050000000 < (1356282012277430143248618753096861830720564521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1356282012277430143248618753096861830720564521 : Int) * 1099511627776 ≤ (1360143279790 : Int) * 1096390259174487583742838450613726776050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082F01LogArgument / pow2z q11EdgeS005G030082F01LogK)) = N3.frac (1360143279790) 1099511627776 := root129_rup_cert (1360143279790 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082F01LogUp = N3.frac (680071639895) (549755813888) := by simp only [q11EdgeS005G030082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1360143279790 : Int) * 549755813888 = (680071639895 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082F01LogArgument / pow2z q11EdgeS005G030082F01LogK)) = q11EdgeS005G030082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082F01LogY_exact : logCoordinate q11EdgeS005G030082F01LogDown = q11EdgeS005G030082F01LogY := by
  have hBridge1 : q11EdgeS005G030082F01LogDown = N3.frac (1360143279789) (1099511627776) := by simp only [q11EdgeS005G030082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1360143279789 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (260631652013 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082F01LogDown - (1 : Rat)) = N3.frac (260631652013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1360143279789 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2459654907565 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082F01LogDown + (1 : Rat)) = N3.frac (2459654907565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (260631652013 : Int) * 1099511627776 * (2459654907565 : Int) = (260631652013 : Int) * 1099511627776 * (2459654907565 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082F01LogDown - (1 : Rat)) / (q11EdgeS005G030082F01LogDown + (1 : Rat))) = N3.frac (260631652013) (2459654907565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082F01LogDown = ((q11EdgeS005G030082F01LogDown - (1 : Rat)) / (q11EdgeS005G030082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082F01LogDown = N3.frac (260631652013) (2459654907565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (260631652013 : Int) * 2459654907565 = (260631652013 : Int) * 2459654907565 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082F01LogDown = q11EdgeS005G030082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082F01LogH0 : Rat := ((5637783891208269410961100636582606598175783791076646499587529628610786040904085947318756384532772419753437345753574468915710812 : Rat) / 5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125)
def q11EdgeS005G030082F01LogH1 : Rat := ((311562295696430812033578635606352169356987132024260015240884551016378898988586143191599002989119021223 : Rat) / 928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125)
def q11EdgeS005G030082F01LogH2 : Rat := ((30939118459912192656573888471166481850066585714343109946272023279777259501792 : Rat) / 153454034391576558956516474068336422013008757041008856298425401944942025578125)
def q11EdgeS005G030082F01LogH3 : Rat := ((3655465273440459265585605239474240659667940699954143 : Rat) / 25364712963526528683042990497245870399112072961733125)
def q11EdgeS005G030082F01LogH4 : Rat := ((67160284629673705379090996 : Rat) / 598940324166550280728693275)
def q11EdgeS005G030082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F01LogP1 : Rat := ((67928858031025526952169 : Rat) / 6049902264308588694229225)
def q11EdgeS005G030082F01LogP2 : Rat := ((4614329753399221230380704908663765038413804561 : Rat) / 36601317407686188575819611107136898122816844100625)
def q11EdgeS005G030082F01LogP3 : Rat := ((313446150726992728399399063307835494792216554898588323027657961042809 : Rat) / 221434393061438036012289284369893826858598495008670788309416164422715765625)
def q11EdgeS005G030082F01LogP4 : Rat := ((21292039073105317811909285945107400843460520721112605157850531948871450220484710850704402721 : Rat) / 1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625)
def q11EdgeS005G030082F01LogP5 : Rat := ((1446343899388019484819321084557868443023727067398690827101074804733045925920299619246892586499340828939216680451849 : Rat) / 8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625)
def q11EdgeS005G030082F01LogP6 : Rat := ((98248489405568644118093024560497014701066330238075298851992474718218751741511887334970169451906774782951355583251103847659540306730610481 : Rat) / 49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625)
theorem q11EdgeS005G030082F01LogH6_exact : hsum (q11EdgeS005G030082F01LogY ^ 2) 6 0 = q11EdgeS005G030082F01LogH6 := by
  have hBridge1 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge8 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082F01LogH5_exact : hsum (q11EdgeS005G030082F01LogY ^ 2) 5 1 = q11EdgeS005G030082F01LogH5 := by
  have hBridge1 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge8 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (67928858031025526952169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6049902264308588694229225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH6)) = q11EdgeS005G030082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 5 0 q11EdgeS005G030082F01LogH6 q11EdgeS005G030082F01LogH5 q11EdgeS005G030082F01LogH6_exact hBridge32
theorem q11EdgeS005G030082F01LogH4_exact : hsum (q11EdgeS005G030082F01LogY ^ 2) 4 2 = q11EdgeS005G030082F01LogH4 := by
  have hBridge1 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge8 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogH4 = N3.frac (67160284629673705379090996) (598940324166550280728693275) := by simp only [q11EdgeS005G030082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66548924907394475636521475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (67928858031025526952169 : Int) * (1 : Int) * (66548924907394475636521475 : Int) = (67928858031025526952169 : Int) * 6049902264308588694229225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH5) = N3.frac (67928858031025526952169) (66548924907394475636521475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66548924907394475636521475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (598940324166550280728693275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66548924907394475636521475 + (67928858031025526952169 : Int) * 9) * (598940324166550280728693275 : Int) = (67160284629673705379090996 : Int) * 9 * 66548924907394475636521475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH5)) = N3.frac (67160284629673705379090996) (598940324166550280728693275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (598940324166550280728693275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (598940324166550280728693275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (67160284629673705379090996 : Int) * 598940324166550280728693275 = (67160284629673705379090996 : Int) * 598940324166550280728693275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH5)) = q11EdgeS005G030082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 4 1 q11EdgeS005G030082F01LogH5 q11EdgeS005G030082F01LogH4 q11EdgeS005G030082F01LogH5_exact hBridge32
theorem q11EdgeS005G030082F01LogH3_exact : hsum (q11EdgeS005G030082F01LogY ^ 2) 3 3 = q11EdgeS005G030082F01LogH3 := by
  have hBridge1 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge8 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogH3 = N3.frac (3655465273440459265585605239474240659667940699954143) (25364712963526528683042990497245870399112072961733125) := by simp only [q11EdgeS005G030082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F01LogH4 = N3.frac (67160284629673705379090996) (598940324166550280728693275) := by simp only [q11EdgeS005G030082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (598940324166550280728693275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3623530423360932669006141499606552914158867565961875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (67928858031025526952169 : Int) * (67160284629673705379090996 : Int) * (3623530423360932669006141499606552914158867565961875 : Int) = (4562121439932370939923391409669677929867590570324 : Int) * 6049902264308588694229225 * 598940324166550280728693275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH4) = N3.frac (4562121439932370939923391409669677929867590570324) (3623530423360932669006141499606552914158867565961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3623530423360932669006141499606552914158867565961875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25364712963526528683042990497245870399112072961733125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3623530423360932669006141499606552914158867565961875 + (4562121439932370939923391409669677929867590570324 : Int) * 7) * (25364712963526528683042990497245870399112072961733125 : Int) = (3655465273440459265585605239474240659667940699954143 : Int) * 7 * 3623530423360932669006141499606552914158867565961875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH4)) = N3.frac (3655465273440459265585605239474240659667940699954143) (25364712963526528683042990497245870399112072961733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25364712963526528683042990497245870399112072961733125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25364712963526528683042990497245870399112072961733125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3655465273440459265585605239474240659667940699954143 : Int) * 25364712963526528683042990497245870399112072961733125 = (3655465273440459265585605239474240659667940699954143 : Int) * 25364712963526528683042990497245870399112072961733125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH4)) = q11EdgeS005G030082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 3 2 q11EdgeS005G030082F01LogH4 q11EdgeS005G030082F01LogH3 q11EdgeS005G030082F01LogH4_exact hBridge32
theorem q11EdgeS005G030082F01LogH2_exact : hsum (q11EdgeS005G030082F01LogY ^ 2) 2 4 = q11EdgeS005G030082F01LogH2 := by
  have hBridge1 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge8 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogH2 = N3.frac (30939118459912192656573888471166481850066585714343109946272023279777259501792) (153454034391576558956516474068336422013008757041008856298425401944942025578125) := by simp only [q11EdgeS005G030082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F01LogH3 = N3.frac (3655465273440459265585605239474240659667940699954143) (25364712963526528683042990497245870399112072961733125) := by simp only [q11EdgeS005G030082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25364712963526528683042990497245870399112072961733125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (153454034391576558956516474068336422013008757041008856298425401944942025578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (67928858031025526952169 : Int) * (3655465273440459265585605239474240659667940699954143 : Int) * (153454034391576558956516474068336422013008757041008856298425401944942025578125 : Int) = (248311581596880865270593657499197447464834306141338686586942890788854386167 : Int) * 6049902264308588694229225 * 25364712963526528683042990497245870399112072961733125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH3) = N3.frac (248311581596880865270593657499197447464834306141338686586942890788854386167) (153454034391576558956516474068336422013008757041008856298425401944942025578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (153454034391576558956516474068336422013008757041008856298425401944942025578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (153454034391576558956516474068336422013008757041008856298425401944942025578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 153454034391576558956516474068336422013008757041008856298425401944942025578125 + (248311581596880865270593657499197447464834306141338686586942890788854386167 : Int) * 5) * (153454034391576558956516474068336422013008757041008856298425401944942025578125 : Int) = (30939118459912192656573888471166481850066585714343109946272023279777259501792 : Int) * 5 * 153454034391576558956516474068336422013008757041008856298425401944942025578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH3)) = N3.frac (30939118459912192656573888471166481850066585714343109946272023279777259501792) (153454034391576558956516474068336422013008757041008856298425401944942025578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153454034391576558956516474068336422013008757041008856298425401944942025578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (153454034391576558956516474068336422013008757041008856298425401944942025578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30939118459912192656573888471166481850066585714343109946272023279777259501792 : Int) * 153454034391576558956516474068336422013008757041008856298425401944942025578125 = (30939118459912192656573888471166481850066585714343109946272023279777259501792 : Int) * 153454034391576558956516474068336422013008757041008856298425401944942025578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH3)) = q11EdgeS005G030082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 2 3 q11EdgeS005G030082F01LogH3 q11EdgeS005G030082F01LogH2 q11EdgeS005G030082F01LogH3_exact hBridge32
theorem q11EdgeS005G030082F01LogH1_exact : hsum (q11EdgeS005G030082F01LogY ^ 2) 1 5 = q11EdgeS005G030082F01LogH1 := by
  have hBridge1 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge8 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogH1 = N3.frac (311562295696430812033578635606352169356987132024260015240884551016378898988586143191599002989119021223) (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125) := by simp only [q11EdgeS005G030082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F01LogH2 = N3.frac (30939118459912192656573888471166481850066585714343109946272023279777259501792) (153454034391576558956516474068336422013008757041008856298425401944942025578125) := by simp only [q11EdgeS005G030082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (153454034391576558956516474068336422013008757041008856298425401944942025578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (67928858031025526952169 : Int) * (30939118459912192656573888471166481850066585714343109946272023279777259501792 : Int) * (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 : Int) = (2101658985468456481091405612305379857253329136204328492326331482343969648097600286699828145153786848 : Int) * 6049902264308588694229225 * 153454034391576558956516474068336422013008757041008856298425401944942025578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH2) = N3.frac (2101658985468456481091405612305379857253329136204328492326331482343969648097600286699828145153786848) (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 + (2101658985468456481091405612305379857253329136204328492326331482343969648097600286699828145153786848 : Int) * 3) * (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 : Int) = (311562295696430812033578635606352169356987132024260015240884551016378898988586143191599002989119021223 : Int) * 3 * 928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH2)) = N3.frac (311562295696430812033578635606352169356987132024260015240884551016378898988586143191599002989119021223) (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (311562295696430812033578635606352169356987132024260015240884551016378898988586143191599002989119021223 : Int) * 928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 = (311562295696430812033578635606352169356987132024260015240884551016378898988586143191599002989119021223 : Int) * 928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH2)) = q11EdgeS005G030082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 1 4 q11EdgeS005G030082F01LogH2 q11EdgeS005G030082F01LogH1 q11EdgeS005G030082F01LogH2_exact hBridge32
theorem q11EdgeS005G030082F01LogH0_exact : hsum (q11EdgeS005G030082F01LogY ^ 2) 0 6 = q11EdgeS005G030082F01LogH0 := by
  have hBridge1 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge8 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082F01LogH0 = N3.frac (5637783891208269410961100636582606598175783791076646499587529628610786040904085947318756384532772419753437345753574468915710812) (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125) := by simp only [q11EdgeS005G030082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082F01LogH1 = N3.frac (311562295696430812033578635606352169356987132024260015240884551016378898988586143191599002989119021223) (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125) := by simp only [q11EdgeS005G030082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (67928858031025526952169 : Int) * (311562295696430812033578635606352169356987132024260015240884551016378898988586143191599002989119021223 : Int) * (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 : Int) = (21164070952183244139862916166861377105492671081309557421133074706409452256046803754766028426883198763170774321195207616882687 : Int) * 6049902264308588694229225 * 928381910132887066657461689982140368499201408664167060245674658602104788021465628714697524531895703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH1) = N3.frac (21164070952183244139862916166861377105492671081309557421133074706409452256046803754766028426883198763170774321195207616882687) (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 + (21164070952183244139862916166861377105492671081309557421133074706409452256046803754766028426883198763170774321195207616882687 : Int) * 1) * (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 : Int) = (5637783891208269410961100636582606598175783791076646499587529628610786040904085947318756384532772419753437345753574468915710812 : Int) * 1 * 5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH1)) = N3.frac (5637783891208269410961100636582606598175783791076646499587529628610786040904085947318756384532772419753437345753574468915710812) (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5637783891208269410961100636582606598175783791076646499587529628610786040904085947318756384532772419753437345753574468915710812 : Int) * 5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 = (5637783891208269410961100636582606598175783791076646499587529628610786040904085947318756384532772419753437345753574468915710812 : Int) * 5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082F01LogY ^ 2) * q11EdgeS005G030082F01LogH1)) = q11EdgeS005G030082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 0 5 q11EdgeS005G030082F01LogH1 q11EdgeS005G030082F01LogH0 q11EdgeS005G030082F01LogH1_exact hBridge32
theorem q11EdgeS005G030082F01LogP0_exact : (q11EdgeS005G030082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F01LogP0 := by
  have hBridge1 : q11EdgeS005G030082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082F01LogP1_exact : (q11EdgeS005G030082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F01LogP1 := by
  have hBridge1 : q11EdgeS005G030082F01LogP1 = N3.frac (67928858031025526952169) (6049902264308588694229225) := by simp only [q11EdgeS005G030082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge10 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (67928858031025526952169 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 1 * 6049902264308588694229225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F01LogP0 * (q11EdgeS005G030082F01LogY ^ 2)) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67928858031025526952169 : Int) * 6049902264308588694229225 = (67928858031025526952169 : Int) * 6049902264308588694229225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F01LogP0 * (q11EdgeS005G030082F01LogY ^ 2)) = q11EdgeS005G030082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 0 q11EdgeS005G030082F01LogP0 q11EdgeS005G030082F01LogP1 q11EdgeS005G030082F01LogP0_exact hBridge19
theorem q11EdgeS005G030082F01LogP2_exact : (q11EdgeS005G030082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F01LogP2 := by
  have hBridge1 : q11EdgeS005G030082F01LogP2 = N3.frac (4614329753399221230380704908663765038413804561) (36601317407686188575819611107136898122816844100625) := by simp only [q11EdgeS005G030082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F01LogP1 = N3.frac (67928858031025526952169) (6049902264308588694229225) := by simp only [q11EdgeS005G030082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge10 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge9.trans hBridge8
  have hInt11 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36601317407686188575819611107136898122816844100625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67928858031025526952169 : Int) * (67928858031025526952169 : Int) * (36601317407686188575819611107136898122816844100625 : Int) = (4614329753399221230380704908663765038413804561 : Int) * 6049902264308588694229225 * 6049902264308588694229225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F01LogP1 * (q11EdgeS005G030082F01LogY ^ 2)) = N3.frac (4614329753399221230380704908663765038413804561) (36601317407686188575819611107136898122816844100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36601317407686188575819611107136898122816844100625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36601317407686188575819611107136898122816844100625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4614329753399221230380704908663765038413804561 : Int) * 36601317407686188575819611107136898122816844100625 = (4614329753399221230380704908663765038413804561 : Int) * 36601317407686188575819611107136898122816844100625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F01LogP1 * (q11EdgeS005G030082F01LogY ^ 2)) = q11EdgeS005G030082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 1 q11EdgeS005G030082F01LogP1 q11EdgeS005G030082F01LogP2 q11EdgeS005G030082F01LogP1_exact hBridge19
theorem q11EdgeS005G030082F01LogP3_exact : (q11EdgeS005G030082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F01LogP3 := by
  have hBridge1 : q11EdgeS005G030082F01LogP3 = N3.frac (313446150726992728399399063307835494792216554898588323027657961042809) (221434393061438036012289284369893826858598495008670788309416164422715765625) := by simp only [q11EdgeS005G030082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F01LogP2 = N3.frac (4614329753399221230380704908663765038413804561) (36601317407686188575819611107136898122816844100625) := by simp only [q11EdgeS005G030082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge10 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge9.trans hBridge8
  have hInt11 : (36601317407686188575819611107136898122816844100625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (221434393061438036012289284369893826858598495008670788309416164422715765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4614329753399221230380704908663765038413804561 : Int) * (67928858031025526952169 : Int) * (221434393061438036012289284369893826858598495008670788309416164422715765625 : Int) = (313446150726992728399399063307835494792216554898588323027657961042809 : Int) * 36601317407686188575819611107136898122816844100625 * 6049902264308588694229225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F01LogP2 * (q11EdgeS005G030082F01LogY ^ 2)) = N3.frac (313446150726992728399399063307835494792216554898588323027657961042809) (221434393061438036012289284369893826858598495008670788309416164422715765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (221434393061438036012289284369893826858598495008670788309416164422715765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (221434393061438036012289284369893826858598495008670788309416164422715765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (313446150726992728399399063307835494792216554898588323027657961042809 : Int) * 221434393061438036012289284369893826858598495008670788309416164422715765625 = (313446150726992728399399063307835494792216554898588323027657961042809 : Int) * 221434393061438036012289284369893826858598495008670788309416164422715765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F01LogP2 * (q11EdgeS005G030082F01LogY ^ 2)) = q11EdgeS005G030082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 2 q11EdgeS005G030082F01LogP2 q11EdgeS005G030082F01LogP3 q11EdgeS005G030082F01LogP2_exact hBridge19
theorem q11EdgeS005G030082F01LogP4_exact : (q11EdgeS005G030082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F01LogP4 := by
  have hBridge1 : q11EdgeS005G030082F01LogP4 = N3.frac (21292039073105317811909285945107400843460520721112605157850531948871450220484710850704402721) (1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625) := by simp only [q11EdgeS005G030082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F01LogP3 = N3.frac (313446150726992728399399063307835494792216554898588323027657961042809) (221434393061438036012289284369893826858598495008670788309416164422715765625) := by simp only [q11EdgeS005G030082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge10 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge9.trans hBridge8
  have hInt11 : (221434393061438036012289284369893826858598495008670788309416164422715765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (313446150726992728399399063307835494792216554898588323027657961042809 : Int) * (67928858031025526952169 : Int) * (1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625 : Int) = (21292039073105317811909285945107400843460520721112605157850531948871450220484710850704402721 : Int) * 221434393061438036012289284369893826858598495008670788309416164422715765625 * 6049902264308588694229225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F01LogP3 * (q11EdgeS005G030082F01LogY ^ 2)) = N3.frac (21292039073105317811909285945107400843460520721112605157850531948871450220484710850704402721) (1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21292039073105317811909285945107400843460520721112605157850531948871450220484710850704402721 : Int) * 1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625 = (21292039073105317811909285945107400843460520721112605157850531948871450220484710850704402721 : Int) * 1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F01LogP3 * (q11EdgeS005G030082F01LogY ^ 2)) = q11EdgeS005G030082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 3 q11EdgeS005G030082F01LogP3 q11EdgeS005G030082F01LogP4 q11EdgeS005G030082F01LogP3_exact hBridge19
theorem q11EdgeS005G030082F01LogP5_exact : (q11EdgeS005G030082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F01LogP5 := by
  have hBridge1 : q11EdgeS005G030082F01LogP5 = N3.frac (1446343899388019484819321084557868443023727067398690827101074804733045925920299619246892586499340828939216680451849) (8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625) := by simp only [q11EdgeS005G030082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F01LogP4 = N3.frac (21292039073105317811909285945107400843460520721112605157850531948871450220484710850704402721) (1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625) := by simp only [q11EdgeS005G030082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge10 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge9.trans hBridge8
  have hInt11 : (1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21292039073105317811909285945107400843460520721112605157850531948871450220484710850704402721 : Int) * (67928858031025526952169 : Int) * (8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625 : Int) = (1446343899388019484819321084557868443023727067398690827101074804733045925920299619246892586499340828939216680451849 : Int) * 1339656435978192015378732597376825928570276202978596046530555062917900127015101917337225865125390625 * 6049902264308588694229225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F01LogP4 * (q11EdgeS005G030082F01LogY ^ 2)) = N3.frac (1446343899388019484819321084557868443023727067398690827101074804733045925920299619246892586499340828939216680451849) (8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1446343899388019484819321084557868443023727067398690827101074804733045925920299619246892586499340828939216680451849 : Int) * 8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625 = (1446343899388019484819321084557868443023727067398690827101074804733045925920299619246892586499340828939216680451849 : Int) * 8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F01LogP4 * (q11EdgeS005G030082F01LogY ^ 2)) = q11EdgeS005G030082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 4 q11EdgeS005G030082F01LogP4 q11EdgeS005G030082F01LogP5 q11EdgeS005G030082F01LogP4_exact hBridge19
theorem q11EdgeS005G030082F01LogP6_exact : (q11EdgeS005G030082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F01LogP6 := by
  have hBridge1 : q11EdgeS005G030082F01LogP6 = N3.frac (98248489405568644118093024560497014701066330238075298851992474718218751741511887334970169451906774782951355583251103847659540306730610481) (49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625) := by simp only [q11EdgeS005G030082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082F01LogP5 = N3.frac (1446343899388019484819321084557868443023727067398690827101074804733045925920299619246892586499340828939216680451849) (8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625) := by simp only [q11EdgeS005G030082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge10 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge9.trans hBridge8
  have hInt11 : (8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1446343899388019484819321084557868443023727067398690827101074804733045925920299619246892586499340828939216680451849 : Int) * (67928858031025526952169 : Int) * (49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625 : Int) = (98248489405568644118093024560497014701066330238075298851992474718218751741511887334970169451906774782951355583251103847659540306730610481 : Int) * 8104790505420037758760804791364711718716148802302073509619619846903862321281441765604603688464486610375565038141961416015625 * 6049902264308588694229225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082F01LogP5 * (q11EdgeS005G030082F01LogY ^ 2)) = N3.frac (98248489405568644118093024560497014701066330238075298851992474718218751741511887334970169451906774782951355583251103847659540306730610481) (49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98248489405568644118093024560497014701066330238075298851992474718218751741511887334970169451906774782951355583251103847659540306730610481 : Int) * 49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625 = (98248489405568644118093024560497014701066330238075298851992474718218751741511887334970169451906774782951355583251103847659540306730610481 : Int) * 49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082F01LogP5 * (q11EdgeS005G030082F01LogY ^ 2)) = q11EdgeS005G030082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01LogY ^ 2) 5 q11EdgeS005G030082F01LogP5 q11EdgeS005G030082F01LogP6 q11EdgeS005G030082F01LogP5_exact hBridge19
def q11EdgeS005G030082F01LogPositive : QI := ⟨((124501978861 : Rat) / 137438953472), ((996015830891 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082F01LogPositive_exact : logPos q11EdgeS005G030082F01LogArgument q11EdgeS005G030082F01LogK = q11EdgeS005G030082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082F01LogArgument q11EdgeS005G030082F01LogK q11EdgeS005G030082F01LogDown q11EdgeS005G030082F01LogUp q11EdgeS005G030082F01LogY q11EdgeS005G030082F01LogH0 q11EdgeS005G030082F01LogP6 q11EdgeS005G030082F01LogPositive
    q11EdgeS005G030082F01LogDown_exact q11EdgeS005G030082F01LogUp_exact q11EdgeS005G030082F01LogY_exact q11EdgeS005G030082F01LogH0_exact q11EdgeS005G030082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F01LogDown = N3.frac (1360143279789) (1099511627776) := by simp only [q11EdgeS005G030082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F01LogUp = N3.frac (680071639895) (549755813888) := by simp only [q11EdgeS005G030082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F01LogY = N3.frac (260631652013) (2459654907565) := by simp only [q11EdgeS005G030082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082F01LogH0 = N3.frac (5637783891208269410961100636582606598175783791076646499587529628610786040904085947318756384532772419753437345753574468915710812) (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125) := by simp only [q11EdgeS005G030082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F01LogP6 = N3.frac (98248489405568644118093024560497014701066330238075298851992474718218751741511887334970169451906774782951355583251103847659540306730610481) (49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625) := by simp only [q11EdgeS005G030082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1360143279789 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2459654907565 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2459654907565 ≤ (260631652013 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G030082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (260631652013 : Int) * (5637783891208269410961100636582606598175783791076646499587529628610786040904085947318756384532772419753437345753574468915710812 : Int) * (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 : Int) = (1469384929257890723225566068993270700424228601639414425091511570198413516031311712531425564401467556899301849559043984233320825781725664556 : Int) * 2459654907565 * 5616619820256086166821237720415745221070291119995336942166396553904376588648039143563990356105889220990266571432379261298828125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0) = N3.frac (1469384929257890723225566068993270700424228601639414425091511570198413516031311712531425564401467556899301849559043984233320825781725664556) (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1469384929257890723225566068993270700424228601639414425091511570198413516031311712531425564401467556899301849559043984233320825781725664556 : Int) * (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 : Int) = (2938769858515781446451132137986541400848457203278828850183023140396827032062623425062851128802935113798603699118087968466641651563451329112 : Int) * 1 * 13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) = N3.frac (2938769858515781446451132137986541400848457203278828850183023140396827032062623425062851128802935113798603699118087968466641651563451329112) (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (120604727475917620461814701798723152124933001507200547507932679901194302366426748950672540251818892543489195466005688984293991920834500830022254854018253173828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (260631652013 : Int) * (98248489405568644118093024560497014701066330238075298851992474718218751741511887334970169451906774782951355583251103847659540306730610481 : Int) * (120604727475917620461814701798723152124933001507200547507932679901194302366426748950672540251818892543489195466005688984293991920834500830022254854018253173828125 : Int) = (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253 : Int) * 2459654907565 * 49033190430487437426761468718751009040976284157673890697076934157636217773439990095602035545144765489040370883498853132049202502709743507929931640625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) = N3.frac (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253) (120604727475917620461814701798723152124933001507200547507932679901194302366426748950672540251818892543489195466005688984293991920834500830022254854018253173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2459654907565 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (260631652013 : Int) * (260631652013 : Int) * (6049902264308588694229225 : Int) = (67928858031025526952169 : Int) * 2459654907565 * 2459654907565 := by decide +kernel
  have hBridge36 : (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) = N3.frac (67928858031025526952169) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G030082F01LogY ^ 2) = (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogY) := pow_two q11EdgeS005G030082F01LogY
  have hBridge38 : (q11EdgeS005G030082F01LogY ^ 2) = N3.frac (67928858031025526952169) (6049902264308588694229225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6049902264308588694229225 - (67928858031025526952169 : Int) * 1) * (6049902264308588694229225 : Int) = (5981973406277563167277056 : Int) * 1 * 6049902264308588694229225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2)) = N3.frac (5981973406277563167277056) (6049902264308588694229225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (120604727475917620461814701798723152124933001507200547507932679901194302366426748950672540251818892543489195466005688984293991920834500830022254854018253173828125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6049902264308588694229225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (119250566523778931015555756029915215556187934436064136771866835964061975289064756090822190726949114032078282841792412118410853770843350392332486076006400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5981973406277563167277056 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253 : Int) * 6049902264308588694229225 * (119250566523778931015555756029915215556187934436064136771866835964061975289064756090822190726949114032078282841792412118410853770843350392332486076006400000000000 : Int) = (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253 : Int) * 120604727475917620461814701798723152124933001507200547507932679901194302366426748950672540251818892543489195466005688984293991920834500830022254854018253173828125 * (5981973406277563167277056 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))) = N3.frac (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253) (119250566523778931015555756029915215556187934436064136771866835964061975289064756090822190726949114032078282841792412118410853770843350392332486076006400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (119250566523778931015555756029915215556187934436064136771866835964061975289064756090822190726949114032078282841792412118410853770843350392332486076006400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253 : Int) * (59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000 : Int) = (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253 : Int) * 1 * 119250566523778931015555756029915215556187934436064136771866835964061975289064756090822190726949114032078282841792412118410853770843350392332486076006400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2)))) = N3.frac (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253) (59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G030082F01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G030082F01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G030082F01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G030082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((680071639895 : Int) * 1099511627776 - (1360143279789 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G030082F01LogUp - q11EdgeS005G030082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1360143279789 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1360143279789 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1360143279789 : Int) = (1 : Int) * 1099511627776 * (1360143279789 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G030082F01LogUp - q11EdgeS005G030082F01LogDown) / q11EdgeS005G030082F01LogDown) = N3.frac (1) (1360143279789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1967634347642352361756669974493601056677100918195058256735802793407022592269568475498566146994660381529291666889574799953779087218915281473486020254105600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2938769858515781446451132137986541400848457203278828850183023140396827032062623425062851128802935113798603699118087968466641651563451329112 : Int) * 59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000 - (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253 : Int) * 13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625) * (1967634347642352361756669974493601056677100918195058256735802793407022592269568475498566146994660381529291666889574799953779087218915281473486020254105600000000000 : Int) = (418562931923237873204526576694591272556824503708604263040148736615701912529216636314877368128345598470548604199115169039744059481893371057312212872121895146918467 : Int) * 13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 * 59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) = N3.frac (418562931923237873204526576694591272556824503708604263040148736615701912529216636314877368128345598470548604199115169039744059481893371057312212872121895146918467) (1967634347642352361756669974493601056677100918195058256735802793407022592269568475498566146994660381529291666889574799953779087218915281473486020254105600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G030082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1967634347642352361756669974493601056677100918195058256735802793407022592269568475498566146994660381529291666889574799953779087218915281473486020254105600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((418562931923237873204526576694591272556824503708604263040148736615701912529216636314877368128345598470548604199115169039744059481893371057312212872121895146918467 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1967634347642352361756669974493601056677100918195058256735802793407022592269568475498566146994660381529291666889574799953779087218915281473486020254105600000000000) * (19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 : Int) = (17406475901996500829420079622686348237978028489243525499312042467091522794270957206764653703586655483438162328939197334883718940061945794539303123832605981464214415591723 : Int) * 1967634347642352361756669974493601056677100918195058256735802793407022592269568475498566146994660381529291666889574799953779087218915281473486020254105600000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) + ((q11EdgeS005G030082F01LogK : Rat) * L2.lo)) = N3.frac (17406475901996500829420079622686348237978028489243525499312042467091522794270957206764653703586655483438162328939197334883718940061945794539303123832605981464214415591723) (19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2938769858515781446451132137986541400848457203278828850183023140396827032062623425062851128802935113798603699118087968466641651563451329112 : Int) * 59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000 + (25606666101555084078171060454414120201893665002640980733283481062453489935104963946390807170325009464547341313480526349221326673723359752619042548253 : Int) * 13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625) * (393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000 : Int) = (83712586384985582633445842448750112509363167128385848986064608268819724455867713330118859149761478348758010964755058713286754844188395723555590923158950391020633 : Int) * 13814946504819730535281366635088081125102237395119770809715317866642803938000042747981388464010182385206943981521218281597992073639697265625 * 59625283261889465507777878014957607778093967218032068385933417982030987644532378045411095363474557016039141420896206059205426885421675196166243038003200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) = N3.frac (83712586384985582633445842448750112509363167128385848986064608268819724455867713330118859149761478348758010964755058713286754844188395723555590923158950391020633) (393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1360143279789 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((83712586384985582633445842448750112509363167128385848986064608268819724455867713330118859149761478348758010964755058713286754844188395723555590923158950391020633 : Int) * 1360143279789 + (1 : Int) * 393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000) * (393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000 : Int) = (83712586385274910144286846329707996456546168116481039510497517169419155669252735902504140101833680264343085708126440222615151818997584634247795288901030391020633 : Int) * 393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000 * 1360143279789 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) + ((q11EdgeS005G030082F01LogUp - q11EdgeS005G030082F01LogDown) / q11EdgeS005G030082F01LogDown)) = N3.frac (83712586385274910144286846329707996456546168116481039510497517169419155669252735902504140101833680264343085708126440222615151818997584634247795288901030391020633) (393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G030082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((83712586385274910144286846329707996456546168116481039510497517169419155669252735902504140101833680264343085708126440222615151818997584634247795288901030391020633 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000) * (19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 : Int) = (17406475902027132445815346119772198453677862540496401823228213855271102130928992812146004826370760672175129032928569331513220808030540783932667798242783443277282618914517 : Int) * 393526869528470472351333994898720211335420183639011651347160558681404518453913695099713229398932076305858333377914959990755817443783056294697204050821120000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) + ((q11EdgeS005G030082F01LogUp - q11EdgeS005G030082F01LogDown) / q11EdgeS005G030082F01LogDown)) + ((q11EdgeS005G030082F01LogK : Rat) * L2.hi)) = N3.frac (17406475902027132445815346119772198453677862540496401823228213855271102130928992812146004826370760672175129032928569331513220808030540783932667798242783443277282618914517) (19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (996015830888 : Int) * 19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 ≤ (17406475901996500829420079622686348237978028489243525499312042467091522794270957206764653703586655483438162328939197334883718940061945794539303123832605981464214415591723 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (17406475901996500829420079622686348237978028489243525499312042467091522794270957206764653703586655483438162328939197334883718940061945794539303123832605981464214415591723 : Int) * 1099511627776 < ((996015830888 : Int)+1) * 19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) + ((q11EdgeS005G030082F01LogK : Rat) * L2.lo))) = N3.frac (996015830888) 1099511627776 := root129_rdn_cert (996015830888 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((996015830891 : Int)-1) * 19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 < (17406475902027132445815346119772198453677862540496401823228213855271102130928992812146004826370760672175129032928569331513220808030540783932667798242783443277282618914517 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (17406475902027132445815346119772198453677862540496401823228213855271102130928992812146004826370760672175129032928569331513220808030540783932667798242783443277282618914517 : Int) * 1099511627776 ≤ (996015830891 : Int) * 19215179176194847282779980219664072819112313654248615788435574154365455002632504643540685029244730288371988934468503905798623898622219545639511916544000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) + ((q11EdgeS005G030082F01LogUp - q11EdgeS005G030082F01LogDown) / q11EdgeS005G030082F01LogDown)) + ((q11EdgeS005G030082F01LogK : Rat) * L2.hi))) = N3.frac (996015830891) 1099511627776 := root129_rup_cert (996015830891 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G030082F01LogPositive.lo = N3.frac (124501978861) (137438953472) := by simp only [q11EdgeS005G030082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G030082F01LogPositive.hi = N3.frac (996015830891) (1099511627776) := by simp only [q11EdgeS005G030082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (996015830888 : Int) * 137438953472 = (124501978861 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) + ((q11EdgeS005G030082F01LogK : Rat) * L2.lo))) = q11EdgeS005G030082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (996015830891 : Int) * 1099511627776 = (996015830891 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082F01LogY * q11EdgeS005G030082F01LogP6) / ((1 : Rat) - (q11EdgeS005G030082F01LogY ^ 2))))) + ((q11EdgeS005G030082F01LogUp - q11EdgeS005G030082F01LogDown) / q11EdgeS005G030082F01LogDown)) + ((q11EdgeS005G030082F01LogK : Rat) * L2.hi))) = q11EdgeS005G030082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G030082F01LogValue : QI := ⟨((124501978861 : Rat) / 137438953472), ((996015830891 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082F01LogValue_exact : logI q11EdgeS005G030082F01LogArgument = q11EdgeS005G030082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082F01LogArgument q11EdgeS005G030082F01LogK q11EdgeS005G030082F01LogPositive q11EdgeS005G030082F01LogValue q11EdgeS005G030082F01LogK_exact q11EdgeS005G030082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F01LogArgument = N3.frac (1356282012277430143248618753096861830720564521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (1356282012277430143248618753096861830720564521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F01LogPositive.lo = N3.frac (124501978861) (137438953472) := by simp only [q11EdgeS005G030082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082F01LogPositive.hi = N3.frac (996015830891) (1099511627776) := by simp only [q11EdgeS005G030082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082F01LogValue.lo = N3.frac (124501978861) (137438953472) := by simp only [q11EdgeS005G030082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082F01LogValue.hi = N3.frac (996015830891) (1099511627776) := by simp only [q11EdgeS005G030082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (124501978861 : Int) * 137438953472 = (124501978861 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082F01LogPositive.lo = q11EdgeS005G030082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (996015830891 : Int) * 1099511627776 = (996015830891 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082F01LogPositive.hi = q11EdgeS005G030082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082F01AtanMagnitude : Rat := ((34799383022653896816461 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082F01AtanReduced : Rat := ((12053420822325000000000 : Rat) / 34799383022653896816461)
def q11EdgeS005G030082F01AtanRatio : Rat := ((789076486273300187267 : Rat) / 8897114877231799250932)
def q11EdgeS005G030082F01AtanDown : Rat := ((97514619495 : Rat) / 1099511627776)
def q11EdgeS005G030082F01AtanUp : Rat := ((12189327437 : Rat) / 137438953472)
def q11EdgeS005G030082F01AtanIndex : Nat := 1
theorem q11EdgeS005G030082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082F01AtanArgument = q11EdgeS005G030082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082F01AtanArgument = N3.frac (34799383022653896816461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 12053420822325000000000 ≤ (34799383022653896816461 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G030082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G030082F01AtanMagnitude = N3.frac (34799383022653896816461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34799383022653896816461 : Int) * 12053420822325000000000 = (34799383022653896816461 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082F01AtanArgument = q11EdgeS005G030082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G030082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082F01AtanMagnitude = q11EdgeS005G030082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G030082F01AtanMagnitude = N3.frac (34799383022653896816461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12053420822325000000000 < (34799383022653896816461 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12053420822325000000000 * (34799383022653896816461 : Int) = (12053420822325000000000 : Int) * 1 * (34799383022653896816461 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082F01AtanMagnitude) = N3.frac (12053420822325000000000) (34799383022653896816461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082F01AtanReduced = N3.frac (12053420822325000000000) (34799383022653896816461) := by simp only [q11EdgeS005G030082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12053420822325000000000 : Int) * 34799383022653896816461 = (12053420822325000000000 : Int) * 34799383022653896816461 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082F01AtanMagnitude) = q11EdgeS005G030082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082F01AtanIndex_exact : atIdx q11EdgeS005G030082F01AtanReduced = q11EdgeS005G030082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G030082F01AtanReduced = N3.frac (12053420822325000000000) (34799383022653896816461) := by simp only [q11EdgeS005G030082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (34799383022653896816461 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 34799383022653896816461 ≤ (12053420822325000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (34799383022653896816461 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (12053420822325000000000 : Int) * 8 < (3 : Int) * 34799383022653896816461 := by decide +kernel
  have hBridge25 : q11EdgeS005G030082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G030082F01AtanIndex]
theorem q11EdgeS005G030082F01AtanRatio_exact : (q11EdgeS005G030082F01AtanReduced - (q11EdgeS005G030082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082F01AtanReduced * ((q11EdgeS005G030082F01AtanIndex : Rat) / 4)) = q11EdgeS005G030082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G030082F01AtanReduced = N3.frac (12053420822325000000000) (34799383022653896816461) := by simp only [q11EdgeS005G030082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G030082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G030082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G030082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (139197532090615587265844 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12053420822325000000000 : Int) * 4 - (1 : Int) * 34799383022653896816461) * (139197532090615587265844 : Int) = (13414300266646103183539 : Int) * 34799383022653896816461 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082F01AtanReduced - ((q11EdgeS005G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (13414300266646103183539) (139197532090615587265844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12053420822325000000000 : Int) * (1 : Int) * (34799383022653896816461 : Int) = (3013355205581250000000 : Int) * 34799383022653896816461 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082F01AtanReduced * ((q11EdgeS005G030082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3013355205581250000000) (34799383022653896816461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 34799383022653896816461 + (3013355205581250000000 : Int) * 1) * (34799383022653896816461 : Int) = (37812738228235146816461 : Int) * 1 * 34799383022653896816461 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082F01AtanReduced * ((q11EdgeS005G030082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37812738228235146816461) (34799383022653896816461) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139197532090615587265844 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (34799383022653896816461 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8897114877231799250932 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37812738228235146816461 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (13414300266646103183539 : Int) * 34799383022653896816461 * (8897114877231799250932 : Int) = (789076486273300187267 : Int) * 139197532090615587265844 * (37812738228235146816461 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082F01AtanReduced - ((q11EdgeS005G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F01AtanReduced * ((q11EdgeS005G030082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (789076486273300187267) (8897114877231799250932) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082F01AtanRatio = N3.frac (789076486273300187267) (8897114877231799250932) := by simp only [q11EdgeS005G030082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8897114877231799250932 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8897114877231799250932 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (789076486273300187267 : Int) * 8897114877231799250932 = (789076486273300187267 : Int) * 8897114877231799250932 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082F01AtanReduced - ((q11EdgeS005G030082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082F01AtanReduced * ((q11EdgeS005G030082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082F01AtanDown_exact : rdn q11EdgeS005G030082F01AtanRatio = q11EdgeS005G030082F01AtanDown := by
  have hBridge1 : q11EdgeS005G030082F01AtanRatio = N3.frac (789076486273300187267) (8897114877231799250932) := by simp only [q11EdgeS005G030082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8897114877231799250932 : Nat) := by decide +kernel
  have hInt3 : (97514619495 : Int) * 8897114877231799250932 ≤ (789076486273300187267 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (789076486273300187267 : Int) * 1099511627776 < ((97514619495 : Int)+1) * 8897114877231799250932 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082F01AtanRatio) = N3.frac (97514619495) 1099511627776 := root129_rdn_cert (97514619495 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97514619495 : Int) * 1099511627776 = (97514619495 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082F01AtanRatio) = q11EdgeS005G030082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082F01AtanUp_exact : rup q11EdgeS005G030082F01AtanRatio = q11EdgeS005G030082F01AtanUp := by
  have hBridge1 : q11EdgeS005G030082F01AtanRatio = N3.frac (789076486273300187267) (8897114877231799250932) := by simp only [q11EdgeS005G030082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8897114877231799250932 : Nat) := by decide +kernel
  have hInt3 : ((97514619496 : Int)-1) * 8897114877231799250932 < (789076486273300187267 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (789076486273300187267 : Int) * 1099511627776 ≤ (97514619496 : Int) * 8897114877231799250932 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082F01AtanRatio) = N3.frac (97514619496) 1099511627776 := root129_rup_cert (97514619496 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082F01AtanUp = N3.frac (12189327437) (137438953472) := by simp only [q11EdgeS005G030082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97514619496 : Int) * 137438953472 = (12189327437 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082F01AtanRatio) = q11EdgeS005G030082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082F01AtanH0 : Rat := ((198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G030082F01AtanH1 : Rat := ((163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G030082F01AtanH2 : Rat := ((135287503964828543176243256245617825869751768521074771407664324091568208877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G030082F01AtanH3 : Rat := ((15978798035446181890827152742930970960832804143911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G030082F01AtanH4 : Rat := ((13212602106623629215272711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G030082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082F01AtanP1 : Rat := ((9509101015254634055025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G030082F01AtanP2 : Rat := ((90423002118316712127248425202728474727750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G030082F01AtanP3 : Rat := ((859841461245657373077601958488603780107971476068344749540728140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G030082F01AtanP4 : Rat := ((8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G030082F01AtanP5 : Rat := ((77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G030082F01AtanP6 : Rat := ((739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G030082F01AtanH6_exact : hsum (-q11EdgeS005G030082F01AtanDown ^ 2) 6 0 = q11EdgeS005G030082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge8 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (-9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082F01AtanH5_exact : hsum (-q11EdgeS005G030082F01AtanDown ^ 2) 5 1 = q11EdgeS005G030082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge8 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (-9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9509101015254634055025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH6)) = q11EdgeS005G030082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F01AtanDown ^ 2) 5 0 q11EdgeS005G030082F01AtanH6 q11EdgeS005G030082F01AtanH5 q11EdgeS005G030082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e335d62878b754c : q11EdgeS005G030082F01AtanH4 = N3.frac (13212602106623629215272711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanH4_exact : hsum (-q11EdgeS005G030082F01AtanDown ^ 2) 4 2 = q11EdgeS005G030082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge8 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (-9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F01AtanH4 = N3.frac (13212602106623629215272711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e335d62878b754c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9509101015254634055025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9509101015254634055025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH5) = N3.frac (-9509101015254634055025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9509101015254634055025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212602106623629215272711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH5)) = N3.frac (13212602106623629215272711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13212602106623629215272711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212602106623629215272711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH5)) = q11EdgeS005G030082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F01AtanDown ^ 2) 4 1 q11EdgeS005G030082F01AtanH5 q11EdgeS005G030082F01AtanH4 q11EdgeS005G030082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc51f13b6c09bc55 : q11EdgeS005G030082F01AtanH3 = N3.frac (15978798035446181890827152742930970960832804143911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanH3_exact : hsum (-q11EdgeS005G030082F01AtanDown ^ 2) 3 3 = q11EdgeS005G030082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge8 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (-9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F01AtanH3 = N3.frac (15978798035446181890827152742930970960832804143911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc51f13b6c09bc55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F01AtanH4 = N3.frac (13212602106623629215272711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e335d62878b754c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9509101015254634055025 : Int) * (13212602106623629215272711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13959996456250029916197202421163179340350546975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH4) = N3.frac (-13959996456250029916197202421163179340350546975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13959996456250029916197202421163179340350546975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15978798035446181890827152742930970960832804143911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH4)) = N3.frac (15978798035446181890827152742930970960832804143911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15978798035446181890827152742930970960832804143911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15978798035446181890827152742930970960832804143911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH4)) = q11EdgeS005G030082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F01AtanDown ^ 2) 3 2 q11EdgeS005G030082F01AtanH4 q11EdgeS005G030082F01AtanH3 q11EdgeS005G030082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5876fdf07c184cb : q11EdgeS005G030082F01AtanH2 = N3.frac (135287503964828543176243256245617825869751768521074771407664324091568208877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanH2_exact : hsum (-q11EdgeS005G030082F01AtanDown ^ 2) 2 4 = q11EdgeS005G030082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge8 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (-9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F01AtanH2 = N3.frac (135287503964828543176243256245617825869751768521074771407664324091568208877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5876fdf07c184cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F01AtanH3 = N3.frac (15978798035446181890827152742930970960832804143911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc51f13b6c09bc55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9509101015254634055025 : Int) * (15978798035446181890827152742930970960832804143911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-151944004621410040334130262317379969792898307669577673539870681592702775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH3) = N3.frac (-151944004621410040334130262317379969792898307669577673539870681592702775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-151944004621410040334130262317379969792898307669577673539870681592702775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135287503964828543176243256245617825869751768521074771407664324091568208877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH3)) = N3.frac (135287503964828543176243256245617825869751768521074771407664324091568208877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135287503964828543176243256245617825869751768521074771407664324091568208877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135287503964828543176243256245617825869751768521074771407664324091568208877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH3)) = q11EdgeS005G030082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F01AtanDown ^ 2) 2 3 q11EdgeS005G030082F01AtanH3 q11EdgeS005G030082F01AtanH2 q11EdgeS005G030082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e1145a1ce1d7320 : q11EdgeS005G030082F01AtanH1 = N3.frac (163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanH1_exact : hsum (-q11EdgeS005G030082F01AtanDown ^ 2) 1 5 = q11EdgeS005G030082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge8 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (-9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F01AtanH1 = N3.frac (163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e1145a1ce1d7320
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F01AtanH2 = N3.frac (135287503964828543176243256245617825869751768521074771407664324091568208877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5876fdf07c184cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9509101015254634055025 : Int) * (135287503964828543176243256245617825869751768521074771407664324091568208877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-257292508260643285989392225755987934172756324845887279598440043842635740436294904518545342291385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH2) = N3.frac (-257292508260643285989392225755987934172756324845887279598440043842635740436294904518545342291385) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-257292508260643285989392225755987934172756324845887279598440043842635740436294904518545342291385 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH2)) = N3.frac (163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH2)) = q11EdgeS005G030082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F01AtanDown ^ 2) 1 4 q11EdgeS005G030082F01AtanH2 q11EdgeS005G030082F01AtanH1 q11EdgeS005G030082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03caadd1998c9470 : q11EdgeS005G030082F01AtanH0 = N3.frac (198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanH0_exact : hsum (-q11EdgeS005G030082F01AtanDown ^ 2) 0 6 = q11EdgeS005G030082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge8 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (-9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082F01AtanH0 = N3.frac (198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03caadd1998c9470
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082F01AtanH1 = N3.frac (163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e1145a1ce1d7320
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9509101015254634055025 : Int) * (163699124241128146486448494697787549021889979246924601447126883670783011663800437638212444667242197 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-518877169505868711436305266832153429024707038126219827051467408458181187860594838559935179269697260473856090801966629975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH1) = N3.frac (-518877169505868711436305266832153429024707038126219827051467408458181187860594838559935179269697260473856090801966629975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-518877169505868711436305266832153429024707038126219827051467408458181187860594838559935179269697260473856090801966629975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH1)) = N3.frac (198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082F01AtanDown ^ 2)) * q11EdgeS005G030082F01AtanH1)) = q11EdgeS005G030082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082F01AtanDown ^ 2) 0 5 q11EdgeS005G030082F01AtanH1 q11EdgeS005G030082F01AtanH0 q11EdgeS005G030082F01AtanH1_exact hBridge33
theorem q11EdgeS005G030082F01AtanP0_exact : (q11EdgeS005G030082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G030082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cbc4c0959d2ec3d4 : q11EdgeS005G030082F01AtanP1 = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanP1_exact : (q11EdgeS005G030082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G030082F01AtanP1 = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbc4c0959d2ec3d4
  have hBridge2 : q11EdgeS005G030082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge10 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9509101015254634055025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F01AtanP0 * (q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9509101015254634055025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9509101015254634055025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F01AtanP0 * (q11EdgeS005G030082F01AtanDown ^ 2)) = q11EdgeS005G030082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01AtanDown ^ 2) 0 q11EdgeS005G030082F01AtanP0 q11EdgeS005G030082F01AtanP1 q11EdgeS005G030082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3b28da39d3ae348c : q11EdgeS005G030082F01AtanP2 = N3.frac (90423002118316712127248425202728474727750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanP2_exact : (q11EdgeS005G030082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G030082F01AtanP2 = N3.frac (90423002118316712127248425202728474727750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b28da39d3ae348c
  have hBridge2 : q11EdgeS005G030082F01AtanP1 = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbc4c0959d2ec3d4
  have hBridge3 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge10 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9509101015254634055025 : Int) * (9509101015254634055025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (90423002118316712127248425202728474727750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F01AtanP1 * (q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (90423002118316712127248425202728474727750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90423002118316712127248425202728474727750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (90423002118316712127248425202728474727750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F01AtanP1 * (q11EdgeS005G030082F01AtanDown ^ 2)) = q11EdgeS005G030082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01AtanDown ^ 2) 1 q11EdgeS005G030082F01AtanP1 q11EdgeS005G030082F01AtanP2 q11EdgeS005G030082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d54e9750b5186646 : q11EdgeS005G030082F01AtanP3 = N3.frac (859841461245657373077601958488603780107971476068344749540728140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanP3_exact : (q11EdgeS005G030082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G030082F01AtanP3 = N3.frac (859841461245657373077601958488603780107971476068344749540728140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d54e9750b5186646
  have hBridge2 : q11EdgeS005G030082F01AtanP2 = N3.frac (90423002118316712127248425202728474727750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b28da39d3ae348c
  have hBridge3 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge10 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90423002118316712127248425202728474727750625 : Int) * (9509101015254634055025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (859841461245657373077601958488603780107971476068344749540728140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F01AtanP2 * (q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (859841461245657373077601958488603780107971476068344749540728140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (859841461245657373077601958488603780107971476068344749540728140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (859841461245657373077601958488603780107971476068344749540728140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F01AtanP2 * (q11EdgeS005G030082F01AtanDown ^ 2)) = q11EdgeS005G030082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01AtanDown ^ 2) 2 q11EdgeS005G030082F01AtanP2 q11EdgeS005G030082F01AtanP3 q11EdgeS005G030082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_02952829211c2661 : q11EdgeS005G030082F01AtanP4 = N3.frac (8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanP4_exact : (q11EdgeS005G030082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G030082F01AtanP4 = N3.frac (8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02952829211c2661
  have hBridge2 : q11EdgeS005G030082F01AtanP3 = N3.frac (859841461245657373077601958488603780107971476068344749540728140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d54e9750b5186646
  have hBridge3 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge10 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (859841461245657373077601958488603780107971476068344749540728140625 : Int) * (9509101015254634055025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F01AtanP3 * (q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F01AtanP3 * (q11EdgeS005G030082F01AtanDown ^ 2)) = q11EdgeS005G030082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01AtanDown ^ 2) 3 q11EdgeS005G030082F01AtanP3 q11EdgeS005G030082F01AtanP4 q11EdgeS005G030082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f0c239c73dfad190 : q11EdgeS005G030082F01AtanP5 = N3.frac (77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanP5_exact : (q11EdgeS005G030082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G030082F01AtanP5 = N3.frac (77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0c239c73dfad190
  have hBridge2 : q11EdgeS005G030082F01AtanP4 = N3.frac (8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_02952829211c2661
  have hBridge3 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge10 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8176319312089108608630061581808509122050383273451981476505976113471473847213472187890625 : Int) * (9509101015254634055025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F01AtanP4 * (q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F01AtanP4 * (q11EdgeS005G030082F01AtanDown ^ 2)) = q11EdgeS005G030082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01AtanDown ^ 2) 4 q11EdgeS005G030082F01AtanP4 q11EdgeS005G030082F01AtanP5 q11EdgeS005G030082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a18ebfaf1bf2bce3 : q11EdgeS005G030082F01AtanP6 = N3.frac (739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanP6_exact : (q11EdgeS005G030082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G030082F01AtanP6 = N3.frac (739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a18ebfaf1bf2bce3
  have hBridge2 : q11EdgeS005G030082F01AtanP5 = N3.frac (77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f0c239c73dfad190
  have hBridge3 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (97514619495 : Int) * (97514619495 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9509101015254634055025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082F01AtanDown ^ 2) = (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanDown) := pow_two q11EdgeS005G030082F01AtanDown
  have hBridge10 : (q11EdgeS005G030082F01AtanDown ^ 2) = N3.frac (9509101015254634055025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77749446271632613782385824576240907918817424917518651347278687587161250600502614218924216616497023544931640625 : Int) * (9509101015254634055025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082F01AtanP5 * (q11EdgeS005G030082F01AtanDown ^ 2)) = N3.frac (739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082F01AtanP5 * (q11EdgeS005G030082F01AtanDown ^ 2)) = q11EdgeS005G030082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082F01AtanDown ^ 2) 5 q11EdgeS005G030082F01AtanP5 q11EdgeS005G030082F01AtanP6 q11EdgeS005G030082F01AtanP5_exact hBridge19
def q11EdgeS005G030082F01AtanSeries : QI := ⟨((303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245 : Rat) / (1001 * 2 ^ 520)), ((303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G030082F01AtanShifted : QI := ⟨((546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961 : Rat) / (477313995361328125 * 2 ^ 520)), ((546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G030082F01AtanPositive : QI := ⟨((2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G030082F01AtanValue : QI := ⟨((680245896561 : Rat) / 549755813888), ((340122948281 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_baf5d63d9588a1df : q11EdgeS005G030082F01AtanSeries.lo = N3.frac (303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8d5f393252b462c : q11EdgeS005G030082F01AtanSeries.hi = N3.frac (303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanSeries_exact : atser q11EdgeS005G030082F01AtanRatio = q11EdgeS005G030082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082F01AtanRatio q11EdgeS005G030082F01AtanDown q11EdgeS005G030082F01AtanUp q11EdgeS005G030082F01AtanH0 q11EdgeS005G030082F01AtanP6 q11EdgeS005G030082F01AtanSeries
    q11EdgeS005G030082F01AtanDown_exact q11EdgeS005G030082F01AtanUp_exact q11EdgeS005G030082F01AtanH0_exact q11EdgeS005G030082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F01AtanDown = N3.frac (97514619495) (1099511627776) := by simp only [q11EdgeS005G030082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082F01AtanUp = N3.frac (12189327437) (137438953472) := by simp only [q11EdgeS005G030082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082F01AtanH0 = N3.frac (198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03caadd1998c9470
  have hBridge7 : q11EdgeS005G030082F01AtanP6 = N3.frac (739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a18ebfaf1bf2bce3
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (97514619495 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (97514619495 : Int) * (198314363443186092692069470977399760894362639009723990660909303045171685707436177147922757023300915760090688151099590359977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (19338549691555429879342954666467083428117753633577278554271504257155561728708368706577101980778527649230292161747181619803527231951615 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanH0) = N3.frac (19338549691555429879342954666467083428117753633577278554271504257155561728708368706577101980778527649230292161747181619803527231951615) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (97514619495 : Int) * (739327338477067310205282213673992967806274837537519013217215135976569700772987770748281897397689608705818484388891578313769775390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (72095224093842291538171225405510710232934675655864109360204609768309879606223909838807000649732332885063328897720359864077253366248411865234375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanP6) = N3.frac (72095224093842291538171225405510710232934675655864109360204609768309879606223909838807000649732332885063328897720359864077253366248411865234375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (72095224093842291538171225405510710232934675655864109360204609768309879606223909838807000649732332885063328897720359864077253366248411865234375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (72095224093842291538171225405510710232934675655864109360204609768309879606223909838807000649732332885063328897720359864077253366248411865234375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanP6) / (13 : Rat)) = N3.frac (72095224093842291538171225405510710232934675655864109360204609768309879606223909838807000649732332885063328897720359864077253366248411865234375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((19338549691555429879342954666467083428117753633577278554271504257155561728708368706577101980778527649230292161747181619803527231951615 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (72095224093842291538171225405510710232934675655864109360204609768309879606223909838807000649732332885063328897720359864077253366248411865234375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanH0) - ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanP6) / (13 : Rat))) = N3.frac (303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((19338549691555429879342954666467083428117753633577278554271504257155561728708368706577101980778527649230292161747181619803527231951615 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (72095224093842291538171225405510710232934675655864109360204609768309879606223909838807000649732332885063328897720359864077253366248411865234375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (303925336468290021072574158349161370710762793965634333025387680806213200925146949427115292481390053473969417742566384743831100215879774929024047493280380811995 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanH0) + ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanP6) / (13 : Rat))) = N3.frac (303925336468290021072574158349161370710762793965634333025387680806213200925146949427115292481390053473969417742566384743831100215879774929024047493280380811995) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((12189327437 : Int) * 1099511627776 - (97514619495 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082F01AtanUp - q11EdgeS005G030082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((303925336468290021072574158349161370710762793965634333025387680806213200925146949427115292481390053473969417742566384743831100215879774929024047493280380811995 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanH0) + ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F01AtanUp - q11EdgeS005G030082F01AtanDown)) = N3.frac (303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082F01AtanSeries.lo = N3.frac (303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baf5d63d9588a1df
  have hBridge52 : q11EdgeS005G030082F01AtanSeries.hi = N3.frac (303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8d5f393252b462c
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanH0) - ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanP6) / (13 : Rat))) = q11EdgeS005G030082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanH0) + ((q11EdgeS005G030082F01AtanDown * q11EdgeS005G030082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G030082F01AtanUp - q11EdgeS005G030082F01AtanDown)) = q11EdgeS005G030082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b52e87ab2e9456e2 : q11EdgeS005G030082F01AtanShifted.lo = N3.frac (546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90583d2288bce96c : q11EdgeS005G030082F01AtanShifted.hi = N3.frac (546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanShifted_exact : atanS q11EdgeS005G030082F01AtanReduced = q11EdgeS005G030082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082F01AtanReduced q11EdgeS005G030082F01AtanRatio q11EdgeS005G030082F01AtanIndex q11EdgeS005G030082F01AtanSeries q11EdgeS005G030082F01AtanShifted
    q11EdgeS005G030082F01AtanIndex_exact q11EdgeS005G030082F01AtanRatio_exact q11EdgeS005G030082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082F01AtanSeries.lo = N3.frac (303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_baf5d63d9588a1df
  have hBridge9 : q11EdgeS005G030082F01AtanSeries.hi = N3.frac (303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d8d5f393252b462c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (303925336468278918408063706636264492342050345316258461085336677733371729415242629705655933999274877195869358963302084991180851280460707032005645237853134718245 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G030082F01AtanSeries.lo) = N3.frac (546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (303925336471414891371440466572774349537785753437688679766195316928223217041731946537673877867130479883135973205697371501883628245398118352679015066871977278171 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G030082F01AtanSeries.hi) = N3.frac (546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082F01AtanShifted.lo = N3.frac (546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b52e87ab2e9456e2
  have hBridge21 : q11EdgeS005G030082F01AtanShifted.hi = N3.frac (546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90583d2288bce96c
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G030082F01AtanSeries.lo) = q11EdgeS005G030082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G030082F01AtanSeries.hi) = q11EdgeS005G030082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_06ca8650348f00b0 : q11EdgeS005G030082F01AtanPositive.lo = N3.frac (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf6a02555a4aaf2f : q11EdgeS005G030082F01AtanPositive.hi = N3.frac (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082F01AtanPositive_exact : atanP q11EdgeS005G030082F01AtanMagnitude = q11EdgeS005G030082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082F01AtanMagnitude q11EdgeS005G030082F01AtanReduced q11EdgeS005G030082F01AtanShifted q11EdgeS005G030082F01AtanPositive
    q11EdgeS005G030082F01AtanReduced_exact q11EdgeS005G030082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F01AtanMagnitude = N3.frac (34799383022653896816461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12053420822325000000000 < (34799383022653896816461 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082F01AtanShifted.lo = N3.frac (546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b52e87ab2e9456e2
  have hBridge24 : q11EdgeS005G030082F01AtanShifted.hi = N3.frac (546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90583d2288bce96c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (546279276683680278478660913756380504515857723855295191890864757299673149391979032190456166542868333491078563925830584154690414145491690460427275033041468738957639681588424087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082F01AtanShifted.hi) = N3.frac (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (546279276682184930039325842958316941397670634497294105993731242928614238859364717751320294372211816273708866143935231543036585251524880396317220569174968399267246900178489961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082F01AtanShifted.lo) = N3.frac (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082F01AtanPositive.lo = N3.frac (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06ca8650348f00b0
  have hBridge46 : q11EdgeS005G030082F01AtanPositive.hi = N3.frac (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf6a02555a4aaf2f
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082F01AtanShifted.hi) = q11EdgeS005G030082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082F01AtanShifted.lo) = q11EdgeS005G030082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082F01AtanValue_exact : atanI q11EdgeS005G030082F01AtanArgument = q11EdgeS005G030082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082F01AtanArgument q11EdgeS005G030082F01AtanMagnitude q11EdgeS005G030082F01AtanPositive q11EdgeS005G030082F01AtanValue
    q11EdgeS005G030082F01AtanMagnitude_exact q11EdgeS005G030082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F01AtanArgument = N3.frac (34799383022653896816461) (12053420822325000000000) := by simp only [q11EdgeS005G030082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 12053420822325000000000 ≤ (34799383022653896816461 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G030082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082F01AtanPositive.lo = N3.frac (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06ca8650348f00b0
  have hBridge10 : q11EdgeS005G030082F01AtanPositive.hi = N3.frac (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf6a02555a4aaf2f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1360491793122 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1051687781979618241932194462846276279077175378554064514862407727256905334437179396474690938926165488380183416774048877484573808506993004210388853795775876630328577462766665728 rfl
  have hInt13 : (2027206609811930491518335600450885990698523699914918870096666612330617645517432262543833383201563594451885527851708648557557276461145209029250921853471302832540684733094466153 : Int) * 1099511627776 < ((1360491793122 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 586644217272400764009406980415937096607253965490489412273979602475209630663360218244385742282949542273835368631794938055539428394222635012802074262706811369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS005G030082F01AtanPositive.lo) = N3.frac (1360491793122) 1099511627776 := root129_rdn_cert (1360491793122 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1360491793124 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1057508788360029532929143850763165885903422480299511897092929081496419031478121907451938682348896340655089899911340919661198442950305214004168276964128942979257458715938258943 rfl
  have hInt17 : (2027206609813425839965862331245209648846418796489231022872222273421899325685728513631629830197722809742850609039649576322481199282141238171061542501843881368347032154796813719 : Int) * 1099511627776 ≤ (1360491793124 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 580823210891989473012457592499047489781006863745042030043458248235695933622417707267137998860218689998928885494502895878914793950910425219022651094353745020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS005G030082F01AtanPositive.hi) = N3.frac (1360491793124) 1099511627776 := root129_rup_cert (1360491793124 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G030082F01AtanValue.lo = N3.frac (680245896561) (549755813888) := by simp only [q11EdgeS005G030082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G030082F01AtanValue.hi = N3.frac (340122948281) (274877906944) := by simp only [q11EdgeS005G030082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1360491793122 : Int) * 549755813888 = (680245896561 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G030082F01AtanPositive.lo) = q11EdgeS005G030082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1360491793124 : Int) * 274877906944 = (340122948281 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G030082F01AtanPositive.hi) = q11EdgeS005G030082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G030082F01 : EV := ⟨⟨((-193621840113 : Rat) / 1099511627776), ((-193621840109 : Rat) / 1099511627776)⟩, ⟨((124501978861 : Rat) / 274877906944), ((996015830891 : Rat) / 2199023255552)⟩, ⟨((680245896561 : Rat) / 549755813888), ((340122948281 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G030082F01AtU_exact : edge q11EdgeS005G030082F01U q11EdgeS005G030082Y = q11EdgeS005G030082F01 := by
  refine q11Edge082_exact q11EdgeS005G030082F01U q11EdgeS005G030082Y q11EdgeS005G030082F01LogArgument q11EdgeS005G030082F01AtanArgument q11EdgeS005G030082F01LogValue q11EdgeS005G030082F01AtanValue q11EdgeS005G030082F01
    q11EdgeS005G030082F01LogArgument_exact q11EdgeS005G030082F01AtanArgument_exact q11EdgeS005G030082F01LogValue_exact q11EdgeS005G030082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082F01U = N3.frac (34799383022653896816461) (23413567211923171445000) := by simp only [q11EdgeS005G030082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 23413567211923171445000 ≤ (34799383022653896816461 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G030082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082F01LogValue.lo = N3.frac (124501978861) (137438953472) := by simp only [q11EdgeS005G030082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082F01LogValue.hi = N3.frac (996015830891) (1099511627776) := by simp only [q11EdgeS005G030082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (124501978861 : Int) * (274877906944 : Int) = (124501978861 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.lo) = N3.frac (124501978861) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (996015830891 : Int) * (2199023255552 : Int) = (996015830891 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.hi) = N3.frac (996015830891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082F01AtanValue.lo = N3.frac (680245896561) (549755813888) := by simp only [q11EdgeS005G030082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082F01AtanValue.hi = N3.frac (340122948281) (274877906944) := by simp only [q11EdgeS005G030082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((124501978861 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-150375928083 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.lo) - (1 : Rat)) = N3.frac (-150375928083) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (34799383022653896816461 : Int) * (-150375928083 : Int) * (6435872349306107047736068014080000 : Int) = (-5232989518747373547471841986574263 : Int) * 23413567211923171445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.lo) - (1 : Rat))) = N3.frac (-5232989518747373547471841986574263) (6435872349306107047736068014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (680245896561 : Int) * (40224202183163169048350425088 : Int) = (25622781418467173467263515625 : Int) * 4682713442384634289 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082F01AtanValue.lo) = N3.frac (25622781418467173467263515625) (40224202183163169048350425088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40224202183163169048350425088 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5232989518747373547471841986574263 : Int) * 40224202183163169048350425088 + (25622781418467173467263515625 : Int) * 6435872349306107047736068014080000) * (6435872349306107047736068014080000 : Int) = (-1133344491792625792709679486574263 : Int) * 6435872349306107047736068014080000 * 40224202183163169048350425088 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F01AtanValue.lo)) = N3.frac (-1133344491792625792709679486574263) (6435872349306107047736068014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((996015830891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1203007424661 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.hi) - (1 : Rat)) = N3.frac (-1203007424661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (34799383022653896816461 : Int) * (-1203007424661 : Int) * (51486978794448856381888544112640000 : Int) = (-41863916149874590230706774202144721 : Int) * 23413567211923171445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.hi) - (1 : Rat))) = N3.frac (-41863916149874590230706774202144721) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (340122948281 : Int) * (20112101091581584524175212544 : Int) = (12811390709252420203666640625 : Int) * 4682713442384634289 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082F01AtanValue.hi) = N3.frac (12811390709252420203666640625) (20112101091581584524175212544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (20112101091581584524175212544 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51486978794448856381888544112640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-41863916149874590230706774202144721 : Int) * 20112101091581584524175212544 + (12811390709252420203666640625 : Int) * 51486978794448856381888544112640000) * (51486978794448856381888544112640000 : Int) = (-9066755934188394509320174202144721 : Int) * 51486978794448856381888544112640000 * 20112101091581584524175212544 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F01AtanValue.hi)) = N3.frac (-9066755934188394509320174202144721) (51486978794448856381888544112640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6435872349306107047736068014080000 : Nat) := by decide +kernel
  have hInt79 : (-193621840113 : Int) * 6435872349306107047736068014080000 ≤ (-1133344491792625792709679486574263 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1133344491792625792709679486574263 : Int) * 1099511627776 < ((-193621840113 : Int)+1) * 6435872349306107047736068014080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F01AtanValue.lo))) = N3.frac (-193621840113) 1099511627776 := root129_rdn_cert (-193621840113 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (51486978794448856381888544112640000 : Nat) := by decide +kernel
  have hInt83 : ((-193621840109 : Int)-1) * 51486978794448856381888544112640000 < (-9066755934188394509320174202144721 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-9066755934188394509320174202144721 : Int) * 1099511627776 ≤ (-193621840109 : Int) * 51486978794448856381888544112640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F01AtanValue.hi))) = N3.frac (-193621840109) 1099511627776 := root129_rup_cert (-193621840109 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082F01.g.lo = N3.frac (-193621840113) (1099511627776) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-193621840113 : Int) * 1099511627776 = (-193621840113 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F01AtanValue.lo))) = q11EdgeS005G030082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082F01.g.hi = N3.frac (-193621840109) (1099511627776) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-193621840109 : Int) * 1099511627776 = (-193621840109 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082F01AtanValue.hi))) = q11EdgeS005G030082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082F01.l.lo = N3.frac (124501978861) (274877906944) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (124501978861 : Int) * 274877906944 = (124501978861 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.lo) = q11EdgeS005G030082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082F01.l.hi = N3.frac (996015830891) (2199023255552) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (996015830891 : Int) * 2199023255552 = (996015830891 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082F01LogValue.hi) = q11EdgeS005G030082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082F01.a.lo = N3.frac (680245896561) (549755813888) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (680245896561 : Int) * 549755813888 = (680245896561 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082F01AtanValue.lo = q11EdgeS005G030082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082F01.a.hi = N3.frac (340122948281) (274877906944) := by simp only [q11EdgeS005G030082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (340122948281 : Int) * 274877906944 = (340122948281 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082F01AtanValue.hi = q11EdgeS005G030082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082F01_exact : edge (q11EdgeS005G030082X + frequencyEdge 1) q11EdgeS005G030082Y = q11EdgeS005G030082F01 := by
  rw [q11EdgeS005G030082F01U_exact]
  exact q11EdgeS005G030082F01AtU_exact

end Li2Lean.P0.Q11Data
end
