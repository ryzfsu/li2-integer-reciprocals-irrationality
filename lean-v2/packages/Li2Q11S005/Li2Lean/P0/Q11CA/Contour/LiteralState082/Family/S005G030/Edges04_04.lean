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

def q11EdgeS005G030082P04U : Rat := ((-17881143204173238934789 : Rat) / 23413567211923171445000)
def q11EdgeS005G030082P04LogArgument : Rat := ((465020235808208685237376689776438827394474521 : Rat) / 548195129587243791871419225306863388025000000)
def q11EdgeS005G030082P04AtanArgument : Rat := ((-17881143204173238934789 : Rat) / 12053420822325000000000)
theorem q11EdgeS005G030082P04U_exact : q11EdgeS005G030082X - pinnedEdge 4 = q11EdgeS005G030082P04U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (24 : Int) * 23413567211923171445000) * (23413567211923171445000 : Int) = (-17881143204173238934789 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 4) = N3.frac (-17881143204173238934789) (23413567211923171445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P04U = N3.frac (-17881143204173238934789) (23413567211923171445000) := by simp only [q11EdgeS005G030082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-17881143204173238934789 : Int) * 23413567211923171445000 = (-17881143204173238934789 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 4) = q11EdgeS005G030082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P04LogArgument_exact : q11EdgeS005G030082P04U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P04LogArgument := by
  have hBridge1 : q11EdgeS005G030082P04U = N3.frac (-17881143204173238934789) (23413567211923171445000) := by simp only [q11EdgeS005G030082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-17881143204173238934789 : Int) * (-17881143204173238934789 : Int) * (548195129587243791871419225306863388025000000 : Int) = (319735282288150806018971064776438827394474521 : Int) * 23413567211923171445000 * 23413567211923171445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P04U * q11EdgeS005G030082P04U) = N3.frac (319735282288150806018971064776438827394474521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04U ^ 2) = (q11EdgeS005G030082P04U * q11EdgeS005G030082P04U) := pow_two q11EdgeS005G030082P04U
  have hBridge8 : (q11EdgeS005G030082P04U ^ 2) = N3.frac (319735282288150806018971064776438827394474521) (548195129587243791871419225306863388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((319735282288150806018971064776438827394474521 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 548195129587243791871419225306863388025000000) * (548195129587243791871419225306863388025000000 : Int) = (465020235808208685237376689776438827394474521 : Int) * 548195129587243791871419225306863388025000000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P04U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P04LogArgument = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (465020235808208685237376689776438827394474521 : Int) * 548195129587243791871419225306863388025000000 = (465020235808208685237376689776438827394474521 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P04U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P04AtanArgument_exact : q11EdgeS005G030082P04U / q11EdgeS005G030082Y = q11EdgeS005G030082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P04U = N3.frac (-17881143204173238934789) (23413567211923171445000) := by simp only [q11EdgeS005G030082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-17881143204173238934789 : Int) * 4682713442384634289 * (12053420822325000000000 : Int) = (-17881143204173238934789 : Int) * 23413567211923171445000 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P04U / q11EdgeS005G030082Y) = N3.frac (-17881143204173238934789) (12053420822325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P04AtanArgument = N3.frac (-17881143204173238934789) (12053420822325000000000) := by simp only [q11EdgeS005G030082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-17881143204173238934789 : Int) * 12053420822325000000000 = (-17881143204173238934789 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P04U / q11EdgeS005G030082Y) = q11EdgeS005G030082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P04LogK : Int := 0
def q11EdgeS005G030082P04LogDown : Rat := ((233172062659 : Rat) / 274877906944)
def q11EdgeS005G030082P04LogUp : Rat := ((932688250637 : Rat) / 1099511627776)
def q11EdgeS005G030082P04LogY : Rat := ((-41705844285 : Rat) / 508049969603)
theorem q11EdgeS005G030082P04LogK_exact : logRed q11EdgeS005G030082P04LogArgument = q11EdgeS005G030082P04LogK := by
  have hBridge1 : q11EdgeS005G030082P04LogArgument = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (548195129587243791871419225306863388025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (33239746328856897257835552982389816515307881 : Int) * 465020235808208685237376689776438827394474521 + (-28196446560348559986712270863137654922316981 : Int) * 548195129587243791871419225306863388025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P04LogArgument.num = (465020235808208685237376689776438827394474521 : Int) ∧ q11EdgeS005G030082P04LogArgument.den = (548195129587243791871419225306863388025000000 : Nat) := N3.canonical hInt2 (33239746328856897257835552982389816515307881) (-28196446560348559986712270863137654922316981) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 465020235808208685237376689776438827394474521 := by decide +kernel
  have hInt6 : (465020235808208685237376689776438827394474521 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 465020235808208685237376689776438827394474521 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (465020235808208685237376689776438827394474521 : Int) * 1 * (548195129587243791871419225306863388025000000 : Int) = (465020235808208685237376689776438827394474521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P04LogArgument / pow2z (0 : Int)) = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (465020235808208685237376689776438827394474521 : Int) * 3 ≤ (4 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 548195129587243791871419225306863388025000000 ≤ (465020235808208685237376689776438827394474521 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 465020235808208685237376689776438827394474521 : Int) - (Nat.log2 548195129587243791871419225306863388025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G030082P04LogDown_exact : rdn (q11EdgeS005G030082P04LogArgument / pow2z q11EdgeS005G030082P04LogK) = q11EdgeS005G030082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogArgument = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (465020235808208685237376689776438827394474521 : Int) * 1 * (548195129587243791871419225306863388025000000 : Int) = (465020235808208685237376689776438827394474521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P04LogArgument / pow2z q11EdgeS005G030082P04LogK) = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (548195129587243791871419225306863388025000000 : Nat) := by decide +kernel
  have hInt17 : (932688250636 : Int) * 548195129587243791871419225306863388025000000 ≤ (465020235808208685237376689776438827394474521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (465020235808208685237376689776438827394474521 : Int) * 1099511627776 < ((932688250636 : Int)+1) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082P04LogArgument / pow2z q11EdgeS005G030082P04LogK)) = N3.frac (932688250636) 1099511627776 := root129_rdn_cert (932688250636 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P04LogDown = N3.frac (233172062659) (274877906944) := by simp only [q11EdgeS005G030082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (932688250636 : Int) * 274877906944 = (233172062659 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082P04LogArgument / pow2z q11EdgeS005G030082P04LogK)) = q11EdgeS005G030082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P04LogUp_exact : rup (q11EdgeS005G030082P04LogArgument / pow2z q11EdgeS005G030082P04LogK) = q11EdgeS005G030082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogArgument = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (548195129587243791871419225306863388025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (465020235808208685237376689776438827394474521 : Int) * 1 * (548195129587243791871419225306863388025000000 : Int) = (465020235808208685237376689776438827394474521 : Int) * 548195129587243791871419225306863388025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P04LogArgument / pow2z q11EdgeS005G030082P04LogK) = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (548195129587243791871419225306863388025000000 : Nat) := by decide +kernel
  have hInt17 : ((932688250637 : Int)-1) * 548195129587243791871419225306863388025000000 < (465020235808208685237376689776438827394474521 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (465020235808208685237376689776438827394474521 : Int) * 1099511627776 ≤ (932688250637 : Int) * 548195129587243791871419225306863388025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082P04LogArgument / pow2z q11EdgeS005G030082P04LogK)) = N3.frac (932688250637) 1099511627776 := root129_rup_cert (932688250637 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P04LogUp = N3.frac (932688250637) (1099511627776) := by simp only [q11EdgeS005G030082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (932688250637 : Int) * 1099511627776 = (932688250637 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082P04LogArgument / pow2z q11EdgeS005G030082P04LogK)) = q11EdgeS005G030082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P04LogY_exact : logCoordinate q11EdgeS005G030082P04LogDown = q11EdgeS005G030082P04LogY := by
  have hBridge1 : q11EdgeS005G030082P04LogDown = N3.frac (233172062659) (274877906944) := by simp only [q11EdgeS005G030082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((233172062659 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-41705844285 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P04LogDown - (1 : Rat)) = N3.frac (-41705844285) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((233172062659 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (508049969603 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P04LogDown + (1 : Rat)) = N3.frac (508049969603) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-41705844285 : Int) * 274877906944 * (508049969603 : Int) = (-41705844285 : Int) * 274877906944 * (508049969603 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P04LogDown - (1 : Rat)) / (q11EdgeS005G030082P04LogDown + (1 : Rat))) = N3.frac (-41705844285) (508049969603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P04LogDown = ((q11EdgeS005G030082P04LogDown - (1 : Rat)) / (q11EdgeS005G030082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P04LogDown = N3.frac (-41705844285) (508049969603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-41705844285 : Int) * 508049969603 = (-41705844285 : Int) * 508049969603 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P04LogDown = q11EdgeS005G030082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P04LogH0 : Rat := ((12630931517625984264626669604014817962773833417994137542767100663245535640441278771447236355578469616274395457984675364 : Rat) / 12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539)
def q11EdgeS005G030082P04LogH1 : Rat := ((49023578849033115701444668399515503470728885872570277150458504049563479923076315034252908737611 : Rat) / 146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313)
def q11EdgeS005G030082P04LogH2 : Rat := ((190076160322312885213625570092654426746224438488143447989973054395094944 : Rat) / 945804264356034145029193489679084442245132271940803318054825183254264095)
def q11EdgeS005G030082P04LogH3 : Rat := ((736717860388554884181962175923679700835500524391 : Rat) / 5129989120036215052883864989812077635312668479837)
def q11EdgeS005G030082P04LogH4 : Rat := ((2854916884777423468204724 : Rat) / 25553362389747313173783291)
def q11EdgeS005G030082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P04LogP1 : Rat := ((1739377447524667161225 : Rat) / 258114771613609223977609)
def q11EdgeS005G030082P04LogP2 : Rat := ((3025433904957426264107831415217900143500625 : Rat) / 66623235325145650037452792075481527731333356881)
def q11EdgeS005G030082P04LogP3 : Rat := ((5262371503259434557342506832179821116216300688500368052763265625 : Rat) / 17196441170109711727803517994165171677184223126196423964633185150077529)
def q11EdgeS005G030082P04LogP4 : Rat := ((9153250313265940976940448002236552237705953615121629737482231366806342967429375390625 : Rat) / 4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161)
def q11EdgeS005G030082P04LogP5 : Rat := ((15920957166442872506366445528016212560516293049259285016788515510119281684194646778794853256249094228515625 : Rat) / 1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049)
def q11EdgeS005G030082P04LogP6 : Rat := ((27692553838316961051972561018035290492898025255826732408062028405642785740204511247549507869366072499854602172462199414306640625 : Rat) / 295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841)
theorem q11EdgeS005G030082P04LogH6_exact : hsum (q11EdgeS005G030082P04LogY ^ 2) 6 0 = q11EdgeS005G030082P04LogH6 := by
  have hBridge1 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge8 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P04LogH5_exact : hsum (q11EdgeS005G030082P04LogY ^ 2) 5 1 = q11EdgeS005G030082P04LogH5 := by
  have hBridge1 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge8 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1739377447524667161225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 258114771613609223977609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH6)) = q11EdgeS005G030082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 5 0 q11EdgeS005G030082P04LogH6 q11EdgeS005G030082P04LogH5 q11EdgeS005G030082P04LogH6_exact hBridge32
theorem q11EdgeS005G030082P04LogH4_exact : hsum (q11EdgeS005G030082P04LogY ^ 2) 4 2 = q11EdgeS005G030082P04LogH4 := by
  have hBridge1 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge8 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogH4 = N3.frac (2854916884777423468204724) (25553362389747313173783291) := by simp only [q11EdgeS005G030082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2839262487749701463753699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1739377447524667161225 : Int) * (1 : Int) * (2839262487749701463753699 : Int) = (1739377447524667161225 : Int) * 258114771613609223977609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH5) = N3.frac (1739377447524667161225) (2839262487749701463753699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2839262487749701463753699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25553362389747313173783291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2839262487749701463753699 + (1739377447524667161225 : Int) * 9) * (25553362389747313173783291 : Int) = (2854916884777423468204724 : Int) * 9 * 2839262487749701463753699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH5)) = N3.frac (2854916884777423468204724) (25553362389747313173783291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25553362389747313173783291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25553362389747313173783291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2854916884777423468204724 : Int) * 25553362389747313173783291 = (2854916884777423468204724 : Int) * 25553362389747313173783291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH5)) = q11EdgeS005G030082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 4 1 q11EdgeS005G030082P04LogH5 q11EdgeS005G030082P04LogH4 q11EdgeS005G030082P04LogH5_exact hBridge32
theorem q11EdgeS005G030082P04LogH3_exact : hsum (q11EdgeS005G030082P04LogY ^ 2) 3 3 = q11EdgeS005G030082P04LogH3 := by
  have hBridge1 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge8 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogH3 = N3.frac (736717860388554884181962175923679700835500524391) (5129989120036215052883864989812077635312668479837) := by simp only [q11EdgeS005G030082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P04LogH4 = N3.frac (2854916884777423468204724) (25553362389747313173783291) := by simp only [q11EdgeS005G030082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25553362389747313173783291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (732855588576602150411980712830296805044666925691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1739377447524667161225 : Int) * (2854916884777423468204724 : Int) * (732855588576602150411980712830296805044666925691 : Int) = (551753115993247681425923299054699398690514100 : Int) * 258114771613609223977609 * 25553362389747313173783291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH4) = N3.frac (551753115993247681425923299054699398690514100) (732855588576602150411980712830296805044666925691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (732855588576602150411980712830296805044666925691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5129989120036215052883864989812077635312668479837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 732855588576602150411980712830296805044666925691 + (551753115993247681425923299054699398690514100 : Int) * 7) * (5129989120036215052883864989812077635312668479837 : Int) = (736717860388554884181962175923679700835500524391 : Int) * 7 * 732855588576602150411980712830296805044666925691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH4)) = N3.frac (736717860388554884181962175923679700835500524391) (5129989120036215052883864989812077635312668479837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5129989120036215052883864989812077635312668479837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5129989120036215052883864989812077635312668479837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (736717860388554884181962175923679700835500524391 : Int) * 5129989120036215052883864989812077635312668479837 = (736717860388554884181962175923679700835500524391 : Int) * 5129989120036215052883864989812077635312668479837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH4)) = q11EdgeS005G030082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 3 2 q11EdgeS005G030082P04LogH4 q11EdgeS005G030082P04LogH3 q11EdgeS005G030082P04LogH4_exact hBridge32
theorem q11EdgeS005G030082P04LogH2_exact : hsum (q11EdgeS005G030082P04LogY ^ 2) 2 4 = q11EdgeS005G030082P04LogH2 := by
  have hBridge1 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge8 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogH2 = N3.frac (190076160322312885213625570092654426746224438488143447989973054395094944) (945804264356034145029193489679084442245132271940803318054825183254264095) := by simp only [q11EdgeS005G030082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P04LogH3 = N3.frac (736717860388554884181962175923679700835500524391) (5129989120036215052883864989812077635312668479837) := by simp only [q11EdgeS005G030082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5129989120036215052883864989812077635312668479837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189160852871206829005838697935816888449026454388160663610965036650852819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1739377447524667161225 : Int) * (736717860388554884181962175923679700835500524391 : Int) * (189160852871206829005838697935816888449026454388160663610965036650852819 : Int) = (183061490221211241557374431367507659439596819996556875801603548848425 : Int) * 258114771613609223977609 * 5129989120036215052883864989812077635312668479837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH3) = N3.frac (183061490221211241557374431367507659439596819996556875801603548848425) (189160852871206829005838697935816888449026454388160663610965036650852819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189160852871206829005838697935816888449026454388160663610965036650852819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (945804264356034145029193489679084442245132271940803318054825183254264095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 189160852871206829005838697935816888449026454388160663610965036650852819 + (183061490221211241557374431367507659439596819996556875801603548848425 : Int) * 5) * (945804264356034145029193489679084442245132271940803318054825183254264095 : Int) = (190076160322312885213625570092654426746224438488143447989973054395094944 : Int) * 5 * 189160852871206829005838697935816888449026454388160663610965036650852819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH3)) = N3.frac (190076160322312885213625570092654426746224438488143447989973054395094944) (945804264356034145029193489679084442245132271940803318054825183254264095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (945804264356034145029193489679084442245132271940803318054825183254264095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (945804264356034145029193489679084442245132271940803318054825183254264095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (190076160322312885213625570092654426746224438488143447989973054395094944 : Int) * 945804264356034145029193489679084442245132271940803318054825183254264095 = (190076160322312885213625570092654426746224438488143447989973054395094944 : Int) * 945804264356034145029193489679084442245132271940803318054825183254264095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH3)) = q11EdgeS005G030082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 2 3 q11EdgeS005G030082P04LogH3 q11EdgeS005G030082P04LogH2 q11EdgeS005G030082P04LogH3_exact hBridge32
theorem q11EdgeS005G030082P04LogH1_exact : hsum (q11EdgeS005G030082P04LogY ^ 2) 1 5 = q11EdgeS005G030082P04LogH1 := by
  have hBridge1 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge8 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogH1 = N3.frac (49023578849033115701444668399515503470728885872570277150458504049563479923076315034252908737611) (146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313) := by simp only [q11EdgeS005G030082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P04LogH2 = N3.frac (190076160322312885213625570092654426746224438488143447989973054395094944) (945804264356034145029193489679084442245132271940803318054825183254264095) := by simp only [q11EdgeS005G030082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (945804264356034145029193489679084442245132271940803318054825183254264095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48825210337087087299722106813775731661250276889162845082480781769585470942437688069153210529771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1739377447524667161225 : Int) * (190076160322312885213625570092654426746224438488143447989973054395094944 : Int) * (48825210337087087299722106813775731661250276889162845082480781769585470942437688069153210529771 : Int) = (66122837315342800574187195246590603159536327802477355992574093326002993546208988366566069280 : Int) * 258114771613609223977609 * 945804264356034145029193489679084442245132271940803318054825183254264095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH2) = N3.frac (66122837315342800574187195246590603159536327802477355992574093326002993546208988366566069280) (48825210337087087299722106813775731661250276889162845082480781769585470942437688069153210529771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48825210337087087299722106813775731661250276889162845082480781769585470942437688069153210529771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48825210337087087299722106813775731661250276889162845082480781769585470942437688069153210529771 + (66122837315342800574187195246590603159536327802477355992574093326002993546208988366566069280 : Int) * 3) * (146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313 : Int) = (49023578849033115701444668399515503470728885872570277150458504049563479923076315034252908737611 : Int) * 3 * 48825210337087087299722106813775731661250276889162845082480781769585470942437688069153210529771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH2)) = N3.frac (49023578849033115701444668399515503470728885872570277150458504049563479923076315034252908737611) (146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49023578849033115701444668399515503470728885872570277150458504049563479923076315034252908737611 : Int) * 146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313 = (49023578849033115701444668399515503470728885872570277150458504049563479923076315034252908737611 : Int) * 146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH2)) = q11EdgeS005G030082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 1 4 q11EdgeS005G030082P04LogH2 q11EdgeS005G030082P04LogH1 q11EdgeS005G030082P04LogH2_exact hBridge32
theorem q11EdgeS005G030082P04LogH0_exact : hsum (q11EdgeS005G030082P04LogY ^ 2) 0 6 = q11EdgeS005G030082P04LogH0 := by
  have hBridge1 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge8 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P04LogH0 = N3.frac (12630931517625984264626669604014817962773833417994137542767100663245535640441278771447236355578469616274395457984675364) (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539) := by simp only [q11EdgeS005G030082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P04LogH1 = N3.frac (49023578849033115701444668399515503470728885872570277150458504049563479923076315034252908737611) (146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313) := by simp only [q11EdgeS005G030082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1739377447524667161225 : Int) * (49023578849033115701444668399515503470728885872570277150458504049563479923076315034252908737611 : Int) * (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 : Int) = (28423502482318493718348866394534933754807104036516538476805134020003810899960291647373091176801692108392787252777825 : Int) * 258114771613609223977609 * 146475631011261261899166320441327194983750830667488535247442345308756412827313064207459631589313 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH1) = N3.frac (28423502482318493718348866394534933754807104036516538476805134020003810899960291647373091176801692108392787252777825) (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 + (28423502482318493718348866394534933754807104036516538476805134020003810899960291647373091176801692108392787252777825 : Int) * 1) * (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 : Int) = (12630931517625984264626669604014817962773833417994137542767100663245535640441278771447236355578469616274395457984675364 : Int) * 1 * 12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH1)) = N3.frac (12630931517625984264626669604014817962773833417994137542767100663245535640441278771447236355578469616274395457984675364) (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12630931517625984264626669604014817962773833417994137542767100663245535640441278771447236355578469616274395457984675364 : Int) * 12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 = (12630931517625984264626669604014817962773833417994137542767100663245535640441278771447236355578469616274395457984675364 : Int) * 12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P04LogY ^ 2) * q11EdgeS005G030082P04LogH1)) = q11EdgeS005G030082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 0 5 q11EdgeS005G030082P04LogH1 q11EdgeS005G030082P04LogH0 q11EdgeS005G030082P04LogH1_exact hBridge32
theorem q11EdgeS005G030082P04LogP0_exact : (q11EdgeS005G030082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P04LogP0 := by
  have hBridge1 : q11EdgeS005G030082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P04LogP1_exact : (q11EdgeS005G030082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P04LogP1 := by
  have hBridge1 : q11EdgeS005G030082P04LogP1 = N3.frac (1739377447524667161225) (258114771613609223977609) := by simp only [q11EdgeS005G030082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge10 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1739377447524667161225 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 1 * 258114771613609223977609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P04LogP0 * (q11EdgeS005G030082P04LogY ^ 2)) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1739377447524667161225 : Int) * 258114771613609223977609 = (1739377447524667161225 : Int) * 258114771613609223977609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P04LogP0 * (q11EdgeS005G030082P04LogY ^ 2)) = q11EdgeS005G030082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 0 q11EdgeS005G030082P04LogP0 q11EdgeS005G030082P04LogP1 q11EdgeS005G030082P04LogP0_exact hBridge19
theorem q11EdgeS005G030082P04LogP2_exact : (q11EdgeS005G030082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P04LogP2 := by
  have hBridge1 : q11EdgeS005G030082P04LogP2 = N3.frac (3025433904957426264107831415217900143500625) (66623235325145650037452792075481527731333356881) := by simp only [q11EdgeS005G030082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P04LogP1 = N3.frac (1739377447524667161225) (258114771613609223977609) := by simp only [q11EdgeS005G030082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge10 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge9.trans hBridge8
  have hInt11 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (66623235325145650037452792075481527731333356881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1739377447524667161225 : Int) * (1739377447524667161225 : Int) * (66623235325145650037452792075481527731333356881 : Int) = (3025433904957426264107831415217900143500625 : Int) * 258114771613609223977609 * 258114771613609223977609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P04LogP1 * (q11EdgeS005G030082P04LogY ^ 2)) = N3.frac (3025433904957426264107831415217900143500625) (66623235325145650037452792075481527731333356881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (66623235325145650037452792075481527731333356881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66623235325145650037452792075481527731333356881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3025433904957426264107831415217900143500625 : Int) * 66623235325145650037452792075481527731333356881 = (3025433904957426264107831415217900143500625 : Int) * 66623235325145650037452792075481527731333356881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P04LogP1 * (q11EdgeS005G030082P04LogY ^ 2)) = q11EdgeS005G030082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 1 q11EdgeS005G030082P04LogP1 q11EdgeS005G030082P04LogP2 q11EdgeS005G030082P04LogP1_exact hBridge19
theorem q11EdgeS005G030082P04LogP3_exact : (q11EdgeS005G030082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P04LogP3 := by
  have hBridge1 : q11EdgeS005G030082P04LogP3 = N3.frac (5262371503259434557342506832179821116216300688500368052763265625) (17196441170109711727803517994165171677184223126196423964633185150077529) := by simp only [q11EdgeS005G030082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P04LogP2 = N3.frac (3025433904957426264107831415217900143500625) (66623235325145650037452792075481527731333356881) := by simp only [q11EdgeS005G030082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge10 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge9.trans hBridge8
  have hInt11 : (66623235325145650037452792075481527731333356881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17196441170109711727803517994165171677184223126196423964633185150077529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3025433904957426264107831415217900143500625 : Int) * (1739377447524667161225 : Int) * (17196441170109711727803517994165171677184223126196423964633185150077529 : Int) = (5262371503259434557342506832179821116216300688500368052763265625 : Int) * 66623235325145650037452792075481527731333356881 * 258114771613609223977609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P04LogP2 * (q11EdgeS005G030082P04LogY ^ 2)) = N3.frac (5262371503259434557342506832179821116216300688500368052763265625) (17196441170109711727803517994165171677184223126196423964633185150077529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17196441170109711727803517994165171677184223126196423964633185150077529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17196441170109711727803517994165171677184223126196423964633185150077529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5262371503259434557342506832179821116216300688500368052763265625 : Int) * 17196441170109711727803517994165171677184223126196423964633185150077529 = (5262371503259434557342506832179821116216300688500368052763265625 : Int) * 17196441170109711727803517994165171677184223126196423964633185150077529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P04LogP2 * (q11EdgeS005G030082P04LogY ^ 2)) = q11EdgeS005G030082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 2 q11EdgeS005G030082P04LogP2 q11EdgeS005G030082P04LogP3 q11EdgeS005G030082P04LogP2_exact hBridge19
theorem q11EdgeS005G030082P04LogP4_exact : (q11EdgeS005G030082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P04LogP4 := by
  have hBridge1 : q11EdgeS005G030082P04LogP4 = N3.frac (9153250313265940976940448002236552237705953615121629737482231366806342967429375390625) (4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161) := by simp only [q11EdgeS005G030082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P04LogP3 = N3.frac (5262371503259434557342506832179821116216300688500368052763265625) (17196441170109711727803517994165171677184223126196423964633185150077529) := by simp only [q11EdgeS005G030082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge10 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge9.trans hBridge8
  have hInt11 : (17196441170109711727803517994165171677184223126196423964633185150077529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5262371503259434557342506832179821116216300688500368052763265625 : Int) * (1739377447524667161225 : Int) * (4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161 : Int) = (9153250313265940976940448002236552237705953615121629737482231366806342967429375390625 : Int) * 17196441170109711727803517994165171677184223126196423964633185150077529 * 258114771613609223977609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P04LogP3 * (q11EdgeS005G030082P04LogY ^ 2)) = N3.frac (9153250313265940976940448002236552237705953615121629737482231366806342967429375390625) (4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9153250313265940976940448002236552237705953615121629737482231366806342967429375390625 : Int) * 4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161 = (9153250313265940976940448002236552237705953615121629737482231366806342967429375390625 : Int) * 4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P04LogP3 * (q11EdgeS005G030082P04LogY ^ 2)) = q11EdgeS005G030082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 3 q11EdgeS005G030082P04LogP3 q11EdgeS005G030082P04LogP4 q11EdgeS005G030082P04LogP3_exact hBridge19
theorem q11EdgeS005G030082P04LogP5_exact : (q11EdgeS005G030082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P04LogP5 := by
  have hBridge1 : q11EdgeS005G030082P04LogP5 = N3.frac (15920957166442872506366445528016212560516293049259285016788515510119281684194646778794853256249094228515625) (1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049) := by simp only [q11EdgeS005G030082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P04LogP4 = N3.frac (9153250313265940976940448002236552237705953615121629737482231366806342967429375390625) (4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161) := by simp only [q11EdgeS005G030082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge10 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge9.trans hBridge8
  have hInt11 : (4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9153250313265940976940448002236552237705953615121629737482231366806342967429375390625 : Int) * (1739377447524667161225 : Int) * (1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049 : Int) = (15920957166442872506366445528016212560516293049259285016788515510119281684194646778794853256249094228515625 : Int) * 4438655485189735209065646073979611969204570626287531371134616524507770085676153460832110048161 * 258114771613609223977609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P04LogP4 * (q11EdgeS005G030082P04LogY ^ 2)) = N3.frac (15920957166442872506366445528016212560516293049259285016788515510119281684194646778794853256249094228515625) (1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15920957166442872506366445528016212560516293049259285016788515510119281684194646778794853256249094228515625 : Int) * 1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049 = (15920957166442872506366445528016212560516293049259285016788515510119281684194646778794853256249094228515625 : Int) * 1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P04LogP4 * (q11EdgeS005G030082P04LogY ^ 2)) = q11EdgeS005G030082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 4 q11EdgeS005G030082P04LogP4 q11EdgeS005G030082P04LogP5 q11EdgeS005G030082P04LogP4_exact hBridge19
theorem q11EdgeS005G030082P04LogP6_exact : (q11EdgeS005G030082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P04LogP6 := by
  have hBridge1 : q11EdgeS005G030082P04LogP6 = N3.frac (27692553838316961051972561018035290492898025255826732408062028405642785740204511247549507869366072499854602172462199414306640625) (295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841) := by simp only [q11EdgeS005G030082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P04LogP5 = N3.frac (15920957166442872506366445528016212560516293049259285016788515510119281684194646778794853256249094228515625) (1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049) := by simp only [q11EdgeS005G030082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge10 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge9.trans hBridge8
  have hInt11 : (1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15920957166442872506366445528016212560516293049259285016788515510119281684194646778794853256249094228515625 : Int) * (1739377447524667161225 : Int) * (295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841 : Int) = (27692553838316961051972561018035290492898025255826732408062028405642785740204511247549507869366072499854602172462199414306640625 : Int) * 1145682546831242342809847339783662093547184210359783727662754139020502893594665316345442114945606174924182060975627049 * 258114771613609223977609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P04LogP5 * (q11EdgeS005G030082P04LogY ^ 2)) = N3.frac (27692553838316961051972561018035290492898025255826732408062028405642785740204511247549507869366072499854602172462199414306640625) (295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27692553838316961051972561018035290492898025255826732408062028405642785740204511247549507869366072499854602172462199414306640625 : Int) * 295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841 = (27692553838316961051972561018035290492898025255826732408062028405642785740204511247549507869366072499854602172462199414306640625 : Int) * 295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P04LogP5 * (q11EdgeS005G030082P04LogY ^ 2)) = q11EdgeS005G030082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04LogY ^ 2) 5 q11EdgeS005G030082P04LogP5 q11EdgeS005G030082P04LogP6 q11EdgeS005G030082P04LogP5_exact hBridge19
def q11EdgeS005G030082P04LogPositive : QI := ⟨((-45231263203 : Rat) / 274877906944), ((-90462526405 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082P04LogPositive_exact : logPos q11EdgeS005G030082P04LogArgument q11EdgeS005G030082P04LogK = q11EdgeS005G030082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P04LogArgument q11EdgeS005G030082P04LogK q11EdgeS005G030082P04LogDown q11EdgeS005G030082P04LogUp q11EdgeS005G030082P04LogY q11EdgeS005G030082P04LogH0 q11EdgeS005G030082P04LogP6 q11EdgeS005G030082P04LogPositive
    q11EdgeS005G030082P04LogDown_exact q11EdgeS005G030082P04LogUp_exact q11EdgeS005G030082P04LogY_exact q11EdgeS005G030082P04LogH0_exact q11EdgeS005G030082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P04LogDown = N3.frac (233172062659) (274877906944) := by simp only [q11EdgeS005G030082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P04LogUp = N3.frac (932688250637) (1099511627776) := by simp only [q11EdgeS005G030082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P04LogY = N3.frac (-41705844285) (508049969603) := by simp only [q11EdgeS005G030082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P04LogH0 = N3.frac (12630931517625984264626669604014817962773833417994137542767100663245535640441278771447236355578469616274395457984675364) (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539) := by simp only [q11EdgeS005G030082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P04LogP6 = N3.frac (27692553838316961051972561018035290492898025255826732408062028405642785740204511247549507869366072499854602172462199414306640625) (295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841) := by simp only [q11EdgeS005G030082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (233172062659 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (508049969603 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-41705844285 : Int) * 1 < (0 : Int) * 508049969603 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G030082P04LogY) = N3.frac (41705844285) (508049969603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-41705844285) (508049969603))
  have hInt18 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-41705844285 : Int) * (12630931517625984264626669604014817962773833417994137542767100663245535640441278771447236355578469616274395457984675364 : Int) * (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 : Int) = (-526783663048608032610380116163184608788066423203392817401517228282238532141661721128254543539346544914943638803220130647259694740 : Int) * 508049969603 * 12602508015143665770908320737620283029019026313957621004290295529225531829541318479799863264401667924166002670731897539 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0) = N3.frac (-526783663048608032610380116163184608788066423203392817401517228282238532141661721128254543539346544914943638803220130647259694740) (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-526783663048608032610380116163184608788066423203392817401517228282238532141661721128254543539346544914943638803220130647259694740 : Int) * (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 : Int) = (-1053567326097216065220760232326369217576132846406785634803034456564477064283323442256509087078693089829887277606440261294519389480 : Int) * 1 * 6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) = N3.frac (-1053567326097216065220760232326369217576132846406785634803034456564477064283323442256509087078693089829887277606440261294519389480) (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (150239312060376791796581245831357515099472588732603331356721332050298385615012569075480319981667709430818458532899398844317087149677434980154297508671123 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41705844285 : Int) * (27692553838316961051972561018035290492898025255826732408062028405642785740204511247549507869366072499854602172462199414306640625 : Int) * (150239312060376791796581245831357515099472588732603331356721332050298385615012569075480319981667709430818458532899398844317087149677434980154297508671123 : Int) = (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125 : Int) * 508049969603 * 295717588917044271445676537674613189242573963466438537242502802107383252186086577651715423404903916287142607840120557741288614922994710745841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) = N3.frac (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125) (150239312060376791796581245831357515099472588732603331356721332050298385615012569075480319981667709430818458532899398844317087149677434980154297508671123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (508049969603 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-41705844285 : Int) * (-41705844285 : Int) * (258114771613609223977609 : Int) = (1739377447524667161225 : Int) * 508049969603 * 508049969603 := by decide +kernel
  have hBridge37 : (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) = N3.frac (1739377447524667161225) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G030082P04LogY ^ 2) = (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogY) := pow_two q11EdgeS005G030082P04LogY
  have hBridge39 : (q11EdgeS005G030082P04LogY ^ 2) = N3.frac (1739377447524667161225) (258114771613609223977609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 258114771613609223977609 - (1739377447524667161225 : Int) * 1) * (258114771613609223977609 : Int) = (256375394166084556816384 : Int) * 1 * 258114771613609223977609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2)) = N3.frac (256375394166084556816384) (258114771613609223977609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (150239312060376791796581245831357515099472588732603331356721332050298385615012569075480319981667709430818458532899398844317087149677434980154297508671123 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (258114771613609223977609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (149226883095169665484297845556416391983590448032864721038111254367971088704597008904638527123584598740347939198415573543218148390281210776820587637506048 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (256375394166084556816384 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125 : Int) * 258114771613609223977609 * (149226883095169665484297845556416391983590448032864721038111254367971088704597008904638527123584598740347939198415573543218148390281210776820587637506048 : Int) = (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125 : Int) * 150239312060376791796581245831357515099472588732603331356721332050298385615012569075480319981667709430818458532899398844317087149677434980154297508671123 * (256375394166084556816384 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))) = N3.frac (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125) (149226883095169665484297845556416391983590448032864721038111254367971088704597008904638527123584598740347939198415573543218148390281210776820587637506048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (149226883095169665484297845556416391983590448032864721038111254367971088704597008904638527123584598740347939198415573543218148390281210776820587637506048 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125 : Int) * (74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024 : Int) = (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125 : Int) * 1 * 149226883095169665484297845556416391983590448032864721038111254367971088704597008904638527123584598740347939198415573543218148390281210776820587637506048 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2)))) = N3.frac (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125) (74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G030082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G030082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G030082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G030082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((932688250637 : Int) * 274877906944 - (233172062659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G030082P04LogUp - q11EdgeS005G030082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (932688250636 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (233172062659 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (932688250636 : Int) = (1 : Int) * 1099511627776 * (233172062659 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P04LogUp - q11EdgeS005G030082P04LogDown) / q11EdgeS005G030082P04LogDown) = N3.frac (1) (932688250636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1053567326097216065220760232326369217576132846406785634803034456564477064283323442256509087078693089829887277606440261294519389480 : Int) * 74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024 - (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125 : Int) * 6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017) * (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) = (-135054369254353461082311059348190732803200911047226836360501186787743812285315034592992581477822055554884678400082361726878012292069448316427518826479535 : Int) * 6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 * 74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) = N3.frac (-135054369254353461082311059348190732803200911047226836360501186787743812285315034592992581477822055554884678400082361726878012292069448316427518826479535) (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G030082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-135054369254353461082311059348190732803200911047226836360501186787743812285315034592992581477822055554884678400082361726878012292069448316427518826479535 : Int) * 1 + (0 : Int) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264) * (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) = (-135054369254353461082311059348190732803200911047226836360501186787743812285315034592992581477822055554884678400082361726878012292069448316427518826479535 : Int) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) + ((q11EdgeS005G030082P04LogK : Rat) * L2.lo)) = N3.frac (-135054369254353461082311059348190732803200911047226836360501186787743812285315034592992581477822055554884678400082361726878012292069448316427518826479535) (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1053567326097216065220760232326369217576132846406785634803034456564477064283323442256509087078693089829887277606440261294519389480 : Int) * 74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024 + (1154941338234826244107977421910840901931545939703506990750998035306984837414587810144830863028163541340956723345331203821690955147705078125 : Int) * 6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017) * (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) = (-135054369254328052372869893170820357299918872547384342349827709633947290328538280926569460545998869275898058802172860678964415005585371115414269314760785 : Int) * 6402703814015303258587963912447759331449373085714826485859878976210918244129975831094862701002823740855037765991357362451460507017 * 74613441547584832742148922778208195991795224016432360519055627183985544352298504452319263561792299370173969599207786771609074195140605388410293818753024 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) = N3.frac (-135054369254328052372869893170820357299918872547384342349827709633947290328538280926569460545998869275898058802172860678964415005585371115414269314760785) (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (932688250636 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-135054369254328052372869893170820357299918872547384342349827709633947290328538280926569460545998869275898058802172860678964415005585371115414269314760785 : Int) * 932688250636 + (1 : Int) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264) * (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) = (-135054369253448071461280446964767316143336749870998618135976580528696641156015277539156084860628537910316703462312868157947526017093280194931914322247761 : Int) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 * 932688250636 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) + ((q11EdgeS005G030082P04LogUp - q11EdgeS005G030082P04LogDown) / q11EdgeS005G030082P04LogDown)) = N3.frac (-135054369253448071461280446964767316143336749870998618135976580528696641156015277539156084860628537910316703462312868157947526017093280194931914322247761) (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G030082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-135054369253448071461280446964767316143336749870998618135976580528696641156015277539156084860628537910316703462312868157947526017093280194931914322247761 : Int) * 1 + (0 : Int) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264) * (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Int) = (-135054369253448071461280446964767316143336749870998618135976580528696641156015277539156084860628537910316703462312868157947526017093280194931914322247761 : Int) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) + ((q11EdgeS005G030082P04LogUp - q11EdgeS005G030082P04LogDown) / q11EdgeS005G030082P04LogDown)) + ((q11EdgeS005G030082P04LogK : Rat) * L2.hi)) = N3.frac (-135054369253448071461280446964767316143336749870998618135976580528696641156015277539156084860628537910316703462312868157947526017093280194931914322247761) (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Nat) := by decide +kernel
  have hInt114 : (-180925052812 : Int) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 ≤ (-135054369254353461082311059348190732803200911047226836360501186787743812285315034592992581477822055554884678400082361726878012292069448316427518826479535 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-135054369254353461082311059348190732803200911047226836360501186787743812285315034592992581477822055554884678400082361726878012292069448316427518826479535 : Int) * 1099511627776 < ((-180925052812 : Int)+1) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) + ((q11EdgeS005G030082P04LogK : Rat) * L2.lo))) = N3.frac (-180925052812) 1099511627776 := root129_rdn_cert (-180925052812 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 : Nat) := by decide +kernel
  have hInt118 : ((-180925052810 : Int)-1) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 < (-135054369253448071461280446964767316143336749870998618135976580528696641156015277539156084860628537910316703462312868157947526017093280194931914322247761 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-135054369253448071461280446964767316143336749870998618135976580528696641156015277539156084860628537910316703462312868157947526017093280194931914322247761 : Int) * 1099511627776 ≤ (-180925052810 : Int) * 820747857023433160163638150560290155909747464180755965709611899023840987875283548975511899179715293071913665591285654487699816146546659272513232006283264 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) + ((q11EdgeS005G030082P04LogUp - q11EdgeS005G030082P04LogDown) / q11EdgeS005G030082P04LogDown)) + ((q11EdgeS005G030082P04LogK : Rat) * L2.hi))) = N3.frac (-180925052810) 1099511627776 := root129_rup_cert (-180925052810 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G030082P04LogPositive.lo = N3.frac (-45231263203) (274877906944) := by simp only [q11EdgeS005G030082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G030082P04LogPositive.hi = N3.frac (-90462526405) (549755813888) := by simp only [q11EdgeS005G030082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-180925052812 : Int) * 274877906944 = (-45231263203 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) + ((q11EdgeS005G030082P04LogK : Rat) * L2.lo))) = q11EdgeS005G030082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-180925052810 : Int) * 549755813888 = (-90462526405 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G030082P04LogY * q11EdgeS005G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P04LogY) * q11EdgeS005G030082P04LogP6) / ((1 : Rat) - (q11EdgeS005G030082P04LogY ^ 2))))) + ((q11EdgeS005G030082P04LogUp - q11EdgeS005G030082P04LogDown) / q11EdgeS005G030082P04LogDown)) + ((q11EdgeS005G030082P04LogK : Rat) * L2.hi))) = q11EdgeS005G030082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G030082P04LogValue : QI := ⟨((-45231263203 : Rat) / 274877906944), ((-90462526405 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082P04LogValue_exact : logI q11EdgeS005G030082P04LogArgument = q11EdgeS005G030082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P04LogArgument q11EdgeS005G030082P04LogK q11EdgeS005G030082P04LogPositive q11EdgeS005G030082P04LogValue q11EdgeS005G030082P04LogK_exact q11EdgeS005G030082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P04LogArgument = N3.frac (465020235808208685237376689776438827394474521) (548195129587243791871419225306863388025000000) := by simp only [q11EdgeS005G030082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (548195129587243791871419225306863388025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 548195129587243791871419225306863388025000000 < (465020235808208685237376689776438827394474521 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P04LogPositive.lo = N3.frac (-45231263203) (274877906944) := by simp only [q11EdgeS005G030082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P04LogPositive.hi = N3.frac (-90462526405) (549755813888) := by simp only [q11EdgeS005G030082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P04LogValue.lo = N3.frac (-45231263203) (274877906944) := by simp only [q11EdgeS005G030082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P04LogValue.hi = N3.frac (-90462526405) (549755813888) := by simp only [q11EdgeS005G030082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-45231263203 : Int) * 274877906944 = (-45231263203 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P04LogPositive.lo = q11EdgeS005G030082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-90462526405 : Int) * 549755813888 = (-90462526405 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P04LogPositive.hi = q11EdgeS005G030082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P04AtanMagnitude : Rat := ((17881143204173238934789 : Rat) / 12053420822325000000000)
def q11EdgeS005G030082P04AtanReduced : Rat := ((12053420822325000000000 : Rat) / 17881143204173238934789)
def q11EdgeS005G030082P04AtanRatio : Rat := ((-5429746323219716804367 : Rat) / 107684835283667955739156)
def q11EdgeS005G030082P04AtanDown : Rat := ((-55440203837 : Rat) / 1099511627776)
def q11EdgeS005G030082P04AtanUp : Rat := ((-13860050959 : Rat) / 274877906944)
def q11EdgeS005G030082P04AtanIndex : Nat := 3
theorem q11EdgeS005G030082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P04AtanArgument = q11EdgeS005G030082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P04AtanArgument = N3.frac (-17881143204173238934789) (12053420822325000000000) := by simp only [q11EdgeS005G030082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-17881143204173238934789 : Int) * 1 < (0 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P04AtanArgument) = N3.frac (17881143204173238934789) (12053420822325000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-17881143204173238934789) (12053420822325000000000))
  have hBridge8 : q11EdgeS005G030082P04AtanMagnitude = N3.frac (17881143204173238934789) (12053420822325000000000) := by simp only [q11EdgeS005G030082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17881143204173238934789 : Int) * 12053420822325000000000 = (17881143204173238934789 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P04AtanArgument) = q11EdgeS005G030082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P04AtanMagnitude = q11EdgeS005G030082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P04AtanMagnitude = N3.frac (17881143204173238934789) (12053420822325000000000) := by simp only [q11EdgeS005G030082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 12053420822325000000000 < (17881143204173238934789 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (12053420822325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 12053420822325000000000 * (17881143204173238934789 : Int) = (12053420822325000000000 : Int) * 1 * (17881143204173238934789 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082P04AtanMagnitude) = N3.frac (12053420822325000000000) (17881143204173238934789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082P04AtanReduced = N3.frac (12053420822325000000000) (17881143204173238934789) := by simp only [q11EdgeS005G030082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (12053420822325000000000 : Int) * 17881143204173238934789 = (12053420822325000000000 : Int) * 17881143204173238934789 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082P04AtanMagnitude) = q11EdgeS005G030082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082P04AtanIndex_exact : atIdx q11EdgeS005G030082P04AtanReduced = q11EdgeS005G030082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P04AtanReduced = N3.frac (12053420822325000000000) (17881143204173238934789) := by simp only [q11EdgeS005G030082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (17881143204173238934789 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 17881143204173238934789 ≤ (12053420822325000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (17881143204173238934789 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 17881143204173238934789 ≤ (12053420822325000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (17881143204173238934789 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 17881143204173238934789 ≤ (12053420822325000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G030082P04AtanIndex]
theorem q11EdgeS005G030082P04AtanRatio_exact : (q11EdgeS005G030082P04AtanReduced - (q11EdgeS005G030082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P04AtanReduced * ((q11EdgeS005G030082P04AtanIndex : Rat) / 4)) = q11EdgeS005G030082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P04AtanReduced = N3.frac (12053420822325000000000) (17881143204173238934789) := by simp only [q11EdgeS005G030082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G030082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G030082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (71524572816692955739156 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12053420822325000000000 : Int) * 4 - (3 : Int) * 17881143204173238934789) * (71524572816692955739156 : Int) = (-5429746323219716804367 : Int) * 17881143204173238934789 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P04AtanReduced - ((q11EdgeS005G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5429746323219716804367) (71524572816692955739156) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12053420822325000000000 : Int) * (3 : Int) * (17881143204173238934789 : Int) = (9040065616743750000000 : Int) * 17881143204173238934789 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P04AtanReduced * ((q11EdgeS005G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (9040065616743750000000) (17881143204173238934789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 17881143204173238934789 + (9040065616743750000000 : Int) * 1) * (17881143204173238934789 : Int) = (26921208820916988934789 : Int) * 1 * 17881143204173238934789 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P04AtanReduced * ((q11EdgeS005G030082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (26921208820916988934789) (17881143204173238934789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (71524572816692955739156 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (17881143204173238934789 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (107684835283667955739156 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26921208820916988934789 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-5429746323219716804367 : Int) * 17881143204173238934789 * (107684835283667955739156 : Int) = (-5429746323219716804367 : Int) * 71524572816692955739156 * (26921208820916988934789 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P04AtanReduced - ((q11EdgeS005G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P04AtanReduced * ((q11EdgeS005G030082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5429746323219716804367) (107684835283667955739156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P04AtanRatio = N3.frac (-5429746323219716804367) (107684835283667955739156) := by simp only [q11EdgeS005G030082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (107684835283667955739156 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (107684835283667955739156 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5429746323219716804367 : Int) * 107684835283667955739156 = (-5429746323219716804367 : Int) * 107684835283667955739156 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P04AtanReduced - ((q11EdgeS005G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P04AtanReduced * ((q11EdgeS005G030082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P04AtanDown_exact : rdn q11EdgeS005G030082P04AtanRatio = q11EdgeS005G030082P04AtanDown := by
  have hBridge1 : q11EdgeS005G030082P04AtanRatio = N3.frac (-5429746323219716804367) (107684835283667955739156) := by simp only [q11EdgeS005G030082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (107684835283667955739156 : Nat) := by decide +kernel
  have hInt3 : (-55440203837 : Int) * 107684835283667955739156 ≤ (-5429746323219716804367 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5429746323219716804367 : Int) * 1099511627776 < ((-55440203837 : Int)+1) * 107684835283667955739156 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P04AtanRatio) = N3.frac (-55440203837) 1099511627776 := root129_rdn_cert (-55440203837 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-55440203837 : Int) * 1099511627776 = (-55440203837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P04AtanRatio) = q11EdgeS005G030082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P04AtanUp_exact : rup q11EdgeS005G030082P04AtanRatio = q11EdgeS005G030082P04AtanUp := by
  have hBridge1 : q11EdgeS005G030082P04AtanRatio = N3.frac (-5429746323219716804367) (107684835283667955739156) := by simp only [q11EdgeS005G030082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (107684835283667955739156 : Nat) := by decide +kernel
  have hInt3 : ((-55440203836 : Int)-1) * 107684835283667955739156 < (-5429746323219716804367 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5429746323219716804367 : Int) * 1099511627776 ≤ (-55440203836 : Int) * 107684835283667955739156 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P04AtanRatio) = N3.frac (-55440203836) 1099511627776 := root129_rup_cert (-55440203836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P04AtanUp = N3.frac (-13860050959) (274877906944) := by simp only [q11EdgeS005G030082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-55440203836 : Int) * 274877906944 = (-13860050959 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P04AtanRatio) = q11EdgeS005G030082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P04AtanH0 : Rat := ((8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G030082P04AtanH1 : Rat := ((2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G030082P04AtanH2 : Rat := ((1222205816697181604170385823245959938557227532575855646802376330585231782013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G030082P04AtanH3 : Rat := ((144403142667213803231482911822325063533293296586479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G030082P04AtanH4 : Rat := ((13270521469947527936064815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G030082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P04AtanP1 : Rat := ((3073616201488109522569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G030082P04AtanP2 : Rat := ((9447116554050195074099157986760537120359761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G030082P04AtanP3 : Rat := ((29036810497875199297812704669445585983282237354836766031228946009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G030082P04AtanP4 : Rat := ((89248011185809232346905343653837386088340481825578001074879271703847809589786067977121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G030082P04AtanP5 : Rat := ((274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G030082P04AtanP6 : Rat := ((843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G030082P04AtanH6_exact : hsum (-q11EdgeS005G030082P04AtanDown ^ 2) 6 0 = q11EdgeS005G030082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge8 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (-3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P04AtanH5_exact : hsum (-q11EdgeS005G030082P04AtanDown ^ 2) 5 1 = q11EdgeS005G030082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge8 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (-3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3073616201488109522569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH6)) = q11EdgeS005G030082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P04AtanDown ^ 2) 5 0 q11EdgeS005G030082P04AtanH6 q11EdgeS005G030082P04AtanH5 q11EdgeS005G030082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_18fe45f8665a3163 : q11EdgeS005G030082P04AtanH4 = N3.frac (13270521469947527936064815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanH4_exact : hsum (-q11EdgeS005G030082P04AtanDown ^ 2) 4 2 = q11EdgeS005G030082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge8 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (-3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P04AtanH4 = N3.frac (13270521469947527936064815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18fe45f8665a3163
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3073616201488109522569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3073616201488109522569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH5) = N3.frac (-3073616201488109522569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3073616201488109522569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270521469947527936064815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH5)) = N3.frac (13270521469947527936064815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270521469947527936064815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270521469947527936064815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH5)) = q11EdgeS005G030082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P04AtanDown ^ 2) 4 1 q11EdgeS005G030082P04AtanH5 q11EdgeS005G030082P04AtanH4 q11EdgeS005G030082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3c6f8cc70115e328 : q11EdgeS005G030082P04AtanH3 = N3.frac (144403142667213803231482911822325063533293296586479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanH3_exact : hsum (-q11EdgeS005G030082P04AtanDown ^ 2) 3 3 = q11EdgeS005G030082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge8 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (-3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P04AtanH3 = N3.frac (144403142667213803231482911822325063533293296586479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c6f8cc70115e328
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P04AtanH4 = N3.frac (13270521469947527936064815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_18fe45f8665a3163
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3073616201488109522569 : Int) * (13270521469947527936064815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-40788489792226524383126659512422201806289309735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH4) = N3.frac (-40788489792226524383126659512422201806289309735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-40788489792226524383126659512422201806289309735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144403142667213803231482911822325063533293296586479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH4)) = N3.frac (144403142667213803231482911822325063533293296586479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144403142667213803231482911822325063533293296586479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144403142667213803231482911822325063533293296586479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH4)) = q11EdgeS005G030082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P04AtanDown ^ 2) 3 2 q11EdgeS005G030082P04AtanH4 q11EdgeS005G030082P04AtanH3 q11EdgeS005G030082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f98b398e35ad2994 : q11EdgeS005G030082P04AtanH2 = N3.frac (1222205816697181604170385823245959938557227532575855646802376330585231782013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanH2_exact : hsum (-q11EdgeS005G030082P04AtanDown ^ 2) 2 4 = q11EdgeS005G030082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge8 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (-3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P04AtanH2 = N3.frac (1222205816697181604170385823245959938557227532575855646802376330585231782013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f98b398e35ad2994
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P04AtanH3 = N3.frac (144403142667213803231482911822325063533293296586479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3c6f8cc70115e328
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3073616201488109522569 : Int) * (144403142667213803231482911822325063533293296586479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-443839838847747246167868953776518582243761591789658235179353382110744551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH3) = N3.frac (-443839838847747246167868953776518582243761591789658235179353382110744551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-443839838847747246167868953776518582243761591789658235179353382110744551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222205816697181604170385823245959938557227532575855646802376330585231782013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH3)) = N3.frac (1222205816697181604170385823245959938557227532575855646802376330585231782013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222205816697181604170385823245959938557227532575855646802376330585231782013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222205816697181604170385823245959938557227532575855646802376330585231782013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH3)) = q11EdgeS005G030082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P04AtanDown ^ 2) 2 3 q11EdgeS005G030082P04AtanH3 q11EdgeS005G030082P04AtanH2 q11EdgeS005G030082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c28fed26dc9cf96c : q11EdgeS005G030082P04AtanH1 = N3.frac (2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanH1_exact : hsum (-q11EdgeS005G030082P04AtanDown ^ 2) 1 5 = q11EdgeS005G030082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge8 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (-3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P04AtanH1 = N3.frac (2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c28fed26dc9cf96c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P04AtanH2 = N3.frac (1222205816697181604170385823245959938557227532575855646802376330585231782013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f98b398e35ad2994
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3073616201488109522569 : Int) * (1222205816697181604170385823245959938557227532575855646802376330585231782013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3756591599753463987286383072009001438459570637235674083059020529523070818751880790093570511751397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH2) = N3.frac (-3756591599753463987286383072009001438459570637235674083059020529523070818751880790093570511751397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3756591599753463987286383072009001438459570637235674083059020529523070818751880790093570511751397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH2)) = N3.frac (2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH2)) = q11EdgeS005G030082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P04AtanDown ^ 2) 1 4 q11EdgeS005G030082P04AtanH2 q11EdgeS005G030082P04AtanH1 q11EdgeS005G030082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_097f092973d31489 : q11EdgeS005G030082P04AtanH0 = N3.frac (8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanH0_exact : hsum (-q11EdgeS005G030082P04AtanDown ^ 2) 0 6 = q11EdgeS005G030082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge8 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (-3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P04AtanH0 = N3.frac (8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_097f092973d31489
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P04AtanH1 = N3.frac (2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c28fed26dc9cf96c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3073616201488109522569 : Int) * (2463308434888897681178963687553823690927664152684698275205774036505140712457887954486427639899993883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7571264714736833851996806040175089698510969828047729829750527682049874048785867157624218828593281415491649952137150445427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH1) = N3.frac (-7571264714736833851996806040175089698510969828047729829750527682049874048785867157624218828593281415491649952137150445427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7571264714736833851996806040175089698510969828047729829750527682049874048785867157624218828593281415491649952137150445427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH1)) = N3.frac (8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P04AtanDown ^ 2)) * q11EdgeS005G030082P04AtanH1)) = q11EdgeS005G030082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P04AtanDown ^ 2) 0 5 q11EdgeS005G030082P04AtanH1 q11EdgeS005G030082P04AtanH0 q11EdgeS005G030082P04AtanH1_exact hBridge33
theorem q11EdgeS005G030082P04AtanP0_exact : (q11EdgeS005G030082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8431910316d3086 : q11EdgeS005G030082P04AtanP1 = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanP1_exact : (q11EdgeS005G030082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P04AtanP1 = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8431910316d3086
  have hBridge2 : q11EdgeS005G030082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge10 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3073616201488109522569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P04AtanP0 * (q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3073616201488109522569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3073616201488109522569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P04AtanP0 * (q11EdgeS005G030082P04AtanDown ^ 2)) = q11EdgeS005G030082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04AtanDown ^ 2) 0 q11EdgeS005G030082P04AtanP0 q11EdgeS005G030082P04AtanP1 q11EdgeS005G030082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1d83b1d5ecd0e3d : q11EdgeS005G030082P04AtanP2 = N3.frac (9447116554050195074099157986760537120359761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanP2_exact : (q11EdgeS005G030082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P04AtanP2 = N3.frac (9447116554050195074099157986760537120359761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1d83b1d5ecd0e3d
  have hBridge2 : q11EdgeS005G030082P04AtanP1 = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8431910316d3086
  have hBridge3 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge10 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3073616201488109522569 : Int) * (3073616201488109522569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9447116554050195074099157986760537120359761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P04AtanP1 * (q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (9447116554050195074099157986760537120359761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9447116554050195074099157986760537120359761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9447116554050195074099157986760537120359761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P04AtanP1 * (q11EdgeS005G030082P04AtanDown ^ 2)) = q11EdgeS005G030082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04AtanDown ^ 2) 1 q11EdgeS005G030082P04AtanP1 q11EdgeS005G030082P04AtanP2 q11EdgeS005G030082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9098a3578aa7a9a4 : q11EdgeS005G030082P04AtanP3 = N3.frac (29036810497875199297812704669445585983282237354836766031228946009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanP3_exact : (q11EdgeS005G030082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P04AtanP3 = N3.frac (29036810497875199297812704669445585983282237354836766031228946009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9098a3578aa7a9a4
  have hBridge2 : q11EdgeS005G030082P04AtanP2 = N3.frac (9447116554050195074099157986760537120359761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1d83b1d5ecd0e3d
  have hBridge3 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge10 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9447116554050195074099157986760537120359761 : Int) * (3073616201488109522569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29036810497875199297812704669445585983282237354836766031228946009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P04AtanP2 * (q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (29036810497875199297812704669445585983282237354836766031228946009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29036810497875199297812704669445585983282237354836766031228946009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29036810497875199297812704669445585983282237354836766031228946009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P04AtanP2 * (q11EdgeS005G030082P04AtanDown ^ 2)) = q11EdgeS005G030082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04AtanDown ^ 2) 2 q11EdgeS005G030082P04AtanP2 q11EdgeS005G030082P04AtanP3 q11EdgeS005G030082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6487349f6e7555cf : q11EdgeS005G030082P04AtanP4 = N3.frac (89248011185809232346905343653837386088340481825578001074879271703847809589786067977121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanP4_exact : (q11EdgeS005G030082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P04AtanP4 = N3.frac (89248011185809232346905343653837386088340481825578001074879271703847809589786067977121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6487349f6e7555cf
  have hBridge2 : q11EdgeS005G030082P04AtanP3 = N3.frac (29036810497875199297812704669445585983282237354836766031228946009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9098a3578aa7a9a4
  have hBridge3 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge10 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29036810497875199297812704669445585983282237354836766031228946009 : Int) * (3073616201488109522569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (89248011185809232346905343653837386088340481825578001074879271703847809589786067977121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P04AtanP3 * (q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (89248011185809232346905343653837386088340481825578001074879271703847809589786067977121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89248011185809232346905343653837386088340481825578001074879271703847809589786067977121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (89248011185809232346905343653837386088340481825578001074879271703847809589786067977121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P04AtanP3 * (q11EdgeS005G030082P04AtanDown ^ 2)) = q11EdgeS005G030082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04AtanDown ^ 2) 3 q11EdgeS005G030082P04AtanP3 q11EdgeS005G030082P04AtanP4 q11EdgeS005G030082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_248b29850b51f515 : q11EdgeS005G030082P04AtanP5 = N3.frac (274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanP5_exact : (q11EdgeS005G030082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P04AtanP5 = N3.frac (274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_248b29850b51f515
  have hBridge2 : q11EdgeS005G030082P04AtanP4 = N3.frac (89248011185809232346905343653837386088340481825578001074879271703847809589786067977121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6487349f6e7555cf
  have hBridge3 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge10 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89248011185809232346905343653837386088340481825578001074879271703847809589786067977121 : Int) * (3073616201488109522569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P04AtanP4 * (q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P04AtanP4 * (q11EdgeS005G030082P04AtanDown ^ 2)) = q11EdgeS005G030082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04AtanDown ^ 2) 4 q11EdgeS005G030082P04AtanP4 q11EdgeS005G030082P04AtanP5 q11EdgeS005G030082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b038aaba697cdc60 : q11EdgeS005G030082P04AtanP6 = N3.frac (843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanP6_exact : (q11EdgeS005G030082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P04AtanP6 = N3.frac (843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b038aaba697cdc60
  have hBridge2 : q11EdgeS005G030082P04AtanP5 = N3.frac (274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_248b29850b51f515
  have hBridge3 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55440203837 : Int) * (-55440203837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3073616201488109522569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P04AtanDown ^ 2) = (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanDown) := pow_two q11EdgeS005G030082P04AtanDown
  have hBridge10 : (q11EdgeS005G030082P04AtanDown ^ 2) = N3.frac (3073616201488109522569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274314133131295281966959632416667484376124762671585395334342643265156191724209208157673300316481310925143849 : Int) * (3073616201488109522569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P04AtanP5 * (q11EdgeS005G030082P04AtanDown ^ 2)) = N3.frac (843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P04AtanP5 * (q11EdgeS005G030082P04AtanDown ^ 2)) = q11EdgeS005G030082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P04AtanDown ^ 2) 5 q11EdgeS005G030082P04AtanP5 q11EdgeS005G030082P04AtanP6 q11EdgeS005G030082P04AtanP5_exact hBridge19
def q11EdgeS005G030082P04AtanSeries : QI := ⟨((-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733 : Rat) / (45045 * 2 ^ 520)), ((-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G030082P04AtanShifted : QI := ⟨((8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G030082P04AtanPositive : QI := ⟨((14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G030082P04AtanValue : QI := ⟨((-1074965165569 : Rat) / 1099511627776), ((-1074965165567 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c5aa6ad702b3b134 : q11EdgeS005G030082P04AtanSeries.lo = N3.frac (-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89eeb954242d0eaf : q11EdgeS005G030082P04AtanSeries.hi = N3.frac (-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanSeries_exact : atser q11EdgeS005G030082P04AtanRatio = q11EdgeS005G030082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P04AtanRatio q11EdgeS005G030082P04AtanDown q11EdgeS005G030082P04AtanUp q11EdgeS005G030082P04AtanH0 q11EdgeS005G030082P04AtanP6 q11EdgeS005G030082P04AtanSeries
    q11EdgeS005G030082P04AtanDown_exact q11EdgeS005G030082P04AtanUp_exact q11EdgeS005G030082P04AtanH0_exact q11EdgeS005G030082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P04AtanDown = N3.frac (-55440203837) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P04AtanUp = N3.frac (-13860050959) (274877906944) := by simp only [q11EdgeS005G030082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P04AtanH0 = N3.frac (8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_097f092973d31489
  have hBridge7 : q11EdgeS005G030082P04AtanP6 = N3.frac (843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b038aaba697cdc60
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-55440203837 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-55440203837 : Int) * (8939924562856401429305763124950261054853919602325211742128484142731294136239568872234096930287084304509912840933432914102413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-495631240052162014201009653046080573367463941011319718147789041116845148831924546941658543396731932770432946288453278106002688613558681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanH0) = N3.frac (-495631240052162014201009653046080573367463941011319718147789041116845148831924546941658543396731932770432946288453278106002688613558681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G030082P04AtanDown) = N3.frac (55440203837) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-55440203837) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (55440203837 : Int) * (843136363889515379325155917982328863819766749621521438184631340283906717412604418122524003830790839264596681819580856833037028081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46743651876421738776933019594747165974136483028812091135021356746038297864048346173759507613304412985741543217671394760726687112579332946797 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G030082P04AtanDown) * q11EdgeS005G030082P04AtanP6) = N3.frac (46743651876421738776933019594747165974136483028812091135021356746038297864048346173759507613304412985741543217671394760726687112579332946797) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (46743651876421738776933019594747165974136483028812091135021356746038297864048346173759507613304412985741543217671394760726687112579332946797 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46743651876421738776933019594747165974136483028812091135021356746038297864048346173759507613304412985741543217671394760726687112579332946797 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G030082P04AtanDown) * q11EdgeS005G030082P04AtanP6) / (13 : Rat)) = N3.frac (46743651876421738776933019594747165974136483028812091135021356746038297864048346173759507613304412985741543217671394760726687112579332946797) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-495631240052162014201009653046080573367463941011319718147789041116845148831924546941658543396731932770432946288453278106002688613558681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46743651876421738776933019594747165974136483028812091135021356746038297864048346173759507613304412985741543217671394760726687112579332946797 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanH0) - (((-q11EdgeS005G030082P04AtanDown) * q11EdgeS005G030082P04AtanP6) / (13 : Rat))) = N3.frac (-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-495631240052162014201009653046080573367463941011319718147789041116845148831924546941658543396731932770432946288453278106002688613558681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46743651876421738776933019594747165974136483028812091135021356746038297864048346173759507613304412985741543217671394760726687112579332946797 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7789358240386774653049800428471018704860315864566952642261618616889466588530756854085355554599532579174276925230766003438267234092179880037830077105674157828523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanH0) + (((-q11EdgeS005G030082P04AtanDown) * q11EdgeS005G030082P04AtanP6) / (13 : Rat))) = N3.frac (-7789358240386774653049800428471018704860315864566952642261618616889466588530756854085355554599532579174276925230766003438267234092179880037830077105674157828523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-13860050959 : Int) * 1099511627776 - (-55440203837 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G030082P04AtanUp - q11EdgeS005G030082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7789358240386774653049800428471018704860315864566952642261618616889466588530756854085355554599532579174276925230766003438267234092179880037830077105674157828523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanH0) + (((-q11EdgeS005G030082P04AtanDown) * q11EdgeS005G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P04AtanUp - q11EdgeS005G030082P04AtanDown)) = N3.frac (-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G030082P04AtanSeries.lo = N3.frac (-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5aa6ad702b3b134
  have hBridge53 : q11EdgeS005G030082P04AtanSeries.hi = N3.frac (-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89eeb954242d0eaf
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanH0) - (((-q11EdgeS005G030082P04AtanDown) * q11EdgeS005G030082P04AtanP6) / (13 : Rat))) = q11EdgeS005G030082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G030082P04AtanDown * q11EdgeS005G030082P04AtanH0) + (((-q11EdgeS005G030082P04AtanDown) * q11EdgeS005G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P04AtanUp - q11EdgeS005G030082P04AtanDown)) = q11EdgeS005G030082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2fcafc836448ab96 : q11EdgeS005G030082P04AtanShifted.lo = N3.frac (8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70763c2eecaf960f : q11EdgeS005G030082P04AtanShifted.hi = N3.frac (8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanShifted_exact : atanS q11EdgeS005G030082P04AtanReduced = q11EdgeS005G030082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P04AtanReduced q11EdgeS005G030082P04AtanRatio q11EdgeS005G030082P04AtanIndex q11EdgeS005G030082P04AtanSeries q11EdgeS005G030082P04AtanShifted
    q11EdgeS005G030082P04AtanIndex_exact q11EdgeS005G030082P04AtanRatio_exact q11EdgeS005G030082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P04AtanSeries.lo = N3.frac (-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5aa6ad702b3b134
  have hBridge9 : q11EdgeS005G030082P04AtanSeries.hi = N3.frac (-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89eeb954242d0eaf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7789358240386774976983307932073668429006141656164812843027446006557258154228759104130759752454571563327664685430347994627161732554945571873771767280451479131733 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G030082P04AtanSeries.lo) = N3.frac (8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7789358240246155489600816558408434657644282688324507038925274991399015863284431984110219212241213390761781929389871599325903472763854425973356536294052316850603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G030082P04AtanSeries.hi) = N3.frac (8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P04AtanShifted.lo = N3.frac (8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fcafc836448ab96
  have hBridge21 : q11EdgeS005G030082P04AtanShifted.hi = N3.frac (8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70763c2eecaf960f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G030082P04AtanSeries.lo) = q11EdgeS005G030082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G030082P04AtanSeries.hi) = q11EdgeS005G030082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3ad5cc824e918a90 : q11EdgeS005G030082P04AtanPositive.lo = N3.frac (14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41a51b730e232a3a : q11EdgeS005G030082P04AtanPositive.hi = N3.frac (14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P04AtanPositive_exact : atanP q11EdgeS005G030082P04AtanMagnitude = q11EdgeS005G030082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P04AtanMagnitude q11EdgeS005G030082P04AtanReduced q11EdgeS005G030082P04AtanShifted q11EdgeS005G030082P04AtanPositive
    q11EdgeS005G030082P04AtanReduced_exact q11EdgeS005G030082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P04AtanMagnitude = N3.frac (17881143204173238934789) (12053420822325000000000) := by simp only [q11EdgeS005G030082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 12053420822325000000000 < (17881143204173238934789 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082P04AtanShifted.lo = N3.frac (8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fcafc836448ab96
  have hBridge24 : q11EdgeS005G030082P04AtanShifted.hi = N3.frac (8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70763c2eecaf960f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8745565033310719093374180123192268237221614269820107177078812163488711460392683636305888732477850824519840040868345086466994048584721717440340546776017741237140789860729951301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P04AtanShifted.hi) = N3.frac (14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (8745565033297308574009145659408477131124627610904814772633343082401053542699792141242102517977287023612722854746664444766656217472393591150442979889008809086166640294824700859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P04AtanShifted.lo) = N3.frac (14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082P04AtanPositive.lo = N3.frac (14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ad5cc824e918a90
  have hBridge46 : q11EdgeS005G030082P04AtanPositive.hi = N3.frac (14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41a51b730e232a3a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P04AtanShifted.hi) = q11EdgeS005G030082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P04AtanShifted.lo) = q11EdgeS005G030082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082P04AtanValue_exact : atanI q11EdgeS005G030082P04AtanArgument = q11EdgeS005G030082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P04AtanArgument q11EdgeS005G030082P04AtanMagnitude q11EdgeS005G030082P04AtanPositive q11EdgeS005G030082P04AtanValue
    q11EdgeS005G030082P04AtanMagnitude_exact q11EdgeS005G030082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P04AtanArgument = N3.frac (-17881143204173238934789) (12053420822325000000000) := by simp only [q11EdgeS005G030082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (12053420822325000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-17881143204173238934789 : Int) * 1 < (0 : Int) * 12053420822325000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P04AtanPositive.lo = N3.frac (14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ad5cc824e918a90
  have hBridge10 : q11EdgeS005G030082P04AtanPositive.hi = N3.frac (14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41a51b730e232a3a
  have hBridge11 : (-q11EdgeS005G030082P04AtanPositive.hi) = N3.frac (-14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1074965165569 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3865578615001773646325865571481211790803924774105861073284715134886493799652556684548355267103414715348757281505103597180400892874279785462251488176849336022387123960848318464 rfl
  have hInt14 : (-14415807945163188356037547908423262181072177267973911387160238564753568538206046941204448603152124610536312421905598826023003843330601475955965887750160838822361871199953032261 : Int) * 1099511627776 < ((-1074965165569 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10879409378266397407148547417878708590355939322295124270942770832702540886252299847923334863778620560537411787147490742680618239236660967546466864349494855977612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P04AtanPositive.hi)) = N3.frac (-1074965165569) 1099511627776 := root129_rdn_cert (-1074965165569 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P04AtanPositive.lo) = N3.frac (-14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1074965165567 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3865612679165644556186244196650893713638935921665726381190856688472631222797639335799533188755857217916332437746457320543436087126679002478457484616188743856981350771029180415 rfl
  have hInt19 : (-14415807945149777836598788504673130219707818544111819380808970163183905693792018016302717215222036526966836785129508007943235166875010377966763225202597202906344129871416060859 : Int) * 1099511627776 ≤ (-1074965165567 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10879375314102526497288168792709026667520928174735258963036629279116403463107217196672156942126178057969836630906137019317583044984261750530260867910155448143018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P04AtanPositive.lo)) = N3.frac (-1074965165567) 1099511627776 := root129_rup_cert (-1074965165567 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P04AtanValue.lo = N3.frac (-1074965165569) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P04AtanValue.hi = N3.frac (-1074965165567) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1074965165569 : Int) * 1099511627776 = (-1074965165569 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P04AtanPositive.hi)) = q11EdgeS005G030082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1074965165567 : Int) * 1099511627776 = (-1074965165567 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P04AtanPositive.lo)) = q11EdgeS005G030082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P04 : EV := ⟨⟨((355396111789 : Rat) / 1099511627776), ((355396111791 : Rat) / 1099511627776)⟩, ⟨((-45231263203 : Rat) / 549755813888), ((-90462526405 : Rat) / 1099511627776)⟩, ⟨((-1074965165569 : Rat) / 1099511627776), ((-1074965165567 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082P04AtU_exact : edge q11EdgeS005G030082P04U q11EdgeS005G030082Y = q11EdgeS005G030082P04 := by
  refine q11Edge082_exact q11EdgeS005G030082P04U q11EdgeS005G030082Y q11EdgeS005G030082P04LogArgument q11EdgeS005G030082P04AtanArgument q11EdgeS005G030082P04LogValue q11EdgeS005G030082P04AtanValue q11EdgeS005G030082P04
    q11EdgeS005G030082P04LogArgument_exact q11EdgeS005G030082P04AtanArgument_exact q11EdgeS005G030082P04LogValue_exact q11EdgeS005G030082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P04U = N3.frac (-17881143204173238934789) (23413567211923171445000) := by simp only [q11EdgeS005G030082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-17881143204173238934789 : Int) * 1 < (0 : Int) * 23413567211923171445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P04LogValue.lo = N3.frac (-45231263203) (274877906944) := by simp only [q11EdgeS005G030082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P04LogValue.hi = N3.frac (-90462526405) (549755813888) := by simp only [q11EdgeS005G030082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-45231263203 : Int) * (549755813888 : Int) = (-45231263203 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.lo) = N3.frac (-45231263203) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-90462526405 : Int) * (1099511627776 : Int) = (-90462526405 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.hi) = N3.frac (-90462526405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P04AtanValue.lo = N3.frac (-1074965165569) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P04AtanValue.hi = N3.frac (-1074965165567) (1099511627776) := by simp only [q11EdgeS005G030082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-90462526405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1189974154181 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1189974154181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-17881143204173238934789 : Int) * (-1189974154181 : Int) * (25743489397224428190944272056320000 : Int) = (21278098260175386190820757690702809 : Int) * 23413567211923171445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.hi) - (1 : Rat))) = N3.frac (21278098260175386190820757690702809) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-1074965165569 : Int) * (80448404366326338096700850176 : Int) = (-40490648468573205489149765625 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P04AtanValue.lo) = N3.frac (-40490648468573205489149765625) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((21278098260175386190820757690702809 : Int) * 80448404366326338096700850176 + (-40490648468573205489149765625 : Int) * 25743489397224428190944272056320000) * (25743489397224428190944272056320000 : Int) = (8321090750231960434292832690702809 : Int) * 25743489397224428190944272056320000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P04AtanValue.lo)) = N3.frac (8321090750231960434292832690702809) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-45231263203 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-594987077091 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.lo) - (1 : Rat)) = N3.frac (-594987077091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-17881143204173238934789 : Int) * (-594987077091 : Int) * (12871744698612214095472136028160000 : Int) = (10639049130096633667012465464818799 : Int) * 23413567211923171445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.lo) - (1 : Rat))) = N3.frac (10639049130096633667012465464818799) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-1074965165567 : Int) * (80448404366326338096700850176 : Int) = (-40490648468497871609010234375 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P04AtanValue.hi) = N3.frac (-40490648468497871609010234375) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10639049130096633667012465464818799 : Int) * 80448404366326338096700850176 + (-40490648468497871609010234375 : Int) * 12871744698612214095472136028160000) * (12871744698612214095472136028160000 : Int) = (4160545375136974209570827964818799 : Int) * 12871744698612214095472136028160000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P04AtanValue.hi)) = N3.frac (4160545375136974209570827964818799) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25743489397224428190944272056320000 : Nat) := by decide +kernel
  have hInt79 : (355396111789 : Int) * 25743489397224428190944272056320000 ≤ (8321090750231960434292832690702809 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8321090750231960434292832690702809 : Int) * 1099511627776 < ((355396111789 : Int)+1) * 25743489397224428190944272056320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P04AtanValue.lo))) = N3.frac (355396111789) 1099511627776 := root129_rdn_cert (355396111789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12871744698612214095472136028160000 : Nat) := by decide +kernel
  have hInt83 : ((355396111791 : Int)-1) * 12871744698612214095472136028160000 < (4160545375136974209570827964818799 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4160545375136974209570827964818799 : Int) * 1099511627776 ≤ (355396111791 : Int) * 12871744698612214095472136028160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P04AtanValue.hi))) = N3.frac (355396111791) 1099511627776 := root129_rup_cert (355396111791 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P04.g.lo = N3.frac (355396111789) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (355396111789 : Int) * 1099511627776 = (355396111789 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P04AtanValue.lo))) = q11EdgeS005G030082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P04.g.hi = N3.frac (355396111791) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (355396111791 : Int) * 1099511627776 = (355396111791 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P04AtanValue.hi))) = q11EdgeS005G030082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P04.l.lo = N3.frac (-45231263203) (549755813888) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-45231263203 : Int) * 549755813888 = (-45231263203 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.lo) = q11EdgeS005G030082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P04.l.hi = N3.frac (-90462526405) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-90462526405 : Int) * 1099511627776 = (-90462526405 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P04LogValue.hi) = q11EdgeS005G030082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P04.a.lo = N3.frac (-1074965165569) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1074965165569 : Int) * 1099511627776 = (-1074965165569 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P04AtanValue.lo = q11EdgeS005G030082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P04.a.hi = N3.frac (-1074965165567) (1099511627776) := by simp only [q11EdgeS005G030082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1074965165567 : Int) * 1099511627776 = (-1074965165567 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P04AtanValue.hi = q11EdgeS005G030082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P04_exact : edge (q11EdgeS005G030082X - pinnedEdge 4) q11EdgeS005G030082Y = q11EdgeS005G030082P04 := by
  rw [q11EdgeS005G030082P04U_exact]
  exact q11EdgeS005G030082P04AtU_exact

end Li2Lean.P0.Q11Data
end
