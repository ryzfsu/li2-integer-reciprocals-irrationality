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

def q11EdgeS005G030082P03U : Rat := ((-3738611825670710626041 : Rat) / 5853391802980792861250)
def q11EdgeS005G030082P03LogArgument : Rat := ((23057527978048501431940275376034310147333681 : Rat) / 34262195599202736991963701581678961751562500)
def q11EdgeS005G030082P03AtanArgument : Rat := ((-1246203941890236875347 : Rat) / 1004451735193750000000)
theorem q11EdgeS005G030082P03U_exact : q11EdgeS005G030082X - pinnedEdge 3 = q11EdgeS005G030082P03U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5853391802980792861250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (20 : Int) * 23413567211923171445000) * (5853391802980792861250 : Int) = (-3738611825670710626041 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 3) = N3.frac (-3738611825670710626041) (5853391802980792861250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P03U = N3.frac (-3738611825670710626041) (5853391802980792861250) := by simp only [q11EdgeS005G030082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5853391802980792861250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5853391802980792861250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3738611825670710626041 : Int) * 5853391802980792861250 = (-3738611825670710626041 : Int) * 5853391802980792861250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 3) = q11EdgeS005G030082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P03LogArgument_exact : q11EdgeS005G030082P03U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P03LogArgument := by
  have hBridge1 : q11EdgeS005G030082P03U = N3.frac (-3738611825670710626041) (5853391802980792861250) := by simp only [q11EdgeS005G030082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5853391802980792861250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5853391802980792861250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3738611825670710626041 : Int) * (-3738611825670710626041 : Int) * (34262195599202736991963701581678961751562500 : Int) = (13977218383044883980789923813534310147333681 : Int) * 5853391802980792861250 * 5853391802980792861250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P03U * q11EdgeS005G030082P03U) = N3.frac (13977218383044883980789923813534310147333681) (34262195599202736991963701581678961751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03U ^ 2) = (q11EdgeS005G030082P03U * q11EdgeS005G030082P03U) := pow_two q11EdgeS005G030082P03U
  have hBridge8 : (q11EdgeS005G030082P03U ^ 2) = N3.frac (13977218383044883980789923813534310147333681) (34262195599202736991963701581678961751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2410684164465000000 : Int) * (2410684164465000000 : Int) * (21927805183489751674856769012274535521 : Int) = (5811398140802315168736225000000000000 : Int) * 4682713442384634289 * 4682713442384634289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G030082Y * q11EdgeS005G030082Y) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G030082Y ^ 2) = (q11EdgeS005G030082Y * q11EdgeS005G030082Y) := pow_two q11EdgeS005G030082Y
  have hBridge16 : (q11EdgeS005G030082Y ^ 2) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := hBridge15.trans hBridge14
  have hInt17 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((13977218383044883980789923813534310147333681 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 34262195599202736991963701581678961751562500) * (34262195599202736991963701581678961751562500 : Int) = (23057527978048501431940275376034310147333681 : Int) * 34262195599202736991963701581678961751562500 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P03U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P03LogArgument = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := by simp only [q11EdgeS005G030082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23057527978048501431940275376034310147333681 : Int) * 34262195599202736991963701581678961751562500 = (23057527978048501431940275376034310147333681 : Int) * 34262195599202736991963701581678961751562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P03U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P03AtanArgument_exact : q11EdgeS005G030082P03U / q11EdgeS005G030082Y = q11EdgeS005G030082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P03U = N3.frac (-3738611825670710626041) (5853391802980792861250) := by simp only [q11EdgeS005G030082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5853391802980792861250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1004451735193750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3738611825670710626041 : Int) * 4682713442384634289 * (1004451735193750000000 : Int) = (-1246203941890236875347 : Int) * 5853391802980792861250 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P03U / q11EdgeS005G030082Y) = N3.frac (-1246203941890236875347) (1004451735193750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P03AtanArgument = N3.frac (-1246203941890236875347) (1004451735193750000000) := by simp only [q11EdgeS005G030082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1004451735193750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1004451735193750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1246203941890236875347 : Int) * 1004451735193750000000 = (-1246203941890236875347 : Int) * 1004451735193750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P03U / q11EdgeS005G030082Y) = q11EdgeS005G030082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P03LogK : Int := 0
def q11EdgeS005G030082P03LogDown : Rat := ((92492686459 : Rat) / 137438953472)
def q11EdgeS005G030082P03LogUp : Rat := ((739941491673 : Rat) / 1099511627776)
def q11EdgeS005G030082P03LogY : Rat := ((-44946267013 : Rat) / 229931639931)
theorem q11EdgeS005G030082P03LogK_exact : logRed q11EdgeS005G030082P03LogArgument = q11EdgeS005G030082P03LogK := by
  have hBridge1 : q11EdgeS005G030082P03LogArgument = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := by simp only [q11EdgeS005G030082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34262195599202736991963701581678961751562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-9378740717533060705445295568957694258938279 : Int) * 23057527978048501431940275376034310147333681 + (6311638022941333632050735296570432111732030 : Int) * 34262195599202736991963701581678961751562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P03LogArgument.num = (23057527978048501431940275376034310147333681 : Int) ∧ q11EdgeS005G030082P03LogArgument.den = (34262195599202736991963701581678961751562500 : Nat) := N3.canonical hInt2 (-9378740717533060705445295568957694258938279) (6311638022941333632050735296570432111732030) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23057527978048501431940275376034310147333681 := by decide +kernel
  have hInt6 : (23057527978048501431940275376034310147333681 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 23057527978048501431940275376034310147333681 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34262195599202736991963701581678961751562500 := by decide +kernel
  have hInt9 : (34262195599202736991963701581678961751562500 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 34262195599202736991963701581678961751562500 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23057527978048501431940275376034310147333681 : Int) * 1 * (34262195599202736991963701581678961751562500 : Int) = (23057527978048501431940275376034310147333681 : Int) * 34262195599202736991963701581678961751562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P03LogArgument / pow2z (0 : Int)) = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (34262195599202736991963701581678961751562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (23057527978048501431940275376034310147333681 : Int) * 3 ≤ (4 : Int) * 34262195599202736991963701581678961751562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (34262195599202736991963701581678961751562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 34262195599202736991963701581678961751562500 ≤ (23057527978048501431940275376034310147333681 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23057527978048501431940275376034310147333681 : Int) - (Nat.log2 34262195599202736991963701581678961751562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G030082P03LogDown_exact : rdn (q11EdgeS005G030082P03LogArgument / pow2z q11EdgeS005G030082P03LogK) = q11EdgeS005G030082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogArgument = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := by simp only [q11EdgeS005G030082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23057527978048501431940275376034310147333681 : Int) * 1 * (34262195599202736991963701581678961751562500 : Int) = (23057527978048501431940275376034310147333681 : Int) * 34262195599202736991963701581678961751562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P03LogArgument / pow2z q11EdgeS005G030082P03LogK) = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34262195599202736991963701581678961751562500 : Nat) := by decide +kernel
  have hInt17 : (739941491672 : Int) * 34262195599202736991963701581678961751562500 ≤ (23057527978048501431940275376034310147333681 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23057527978048501431940275376034310147333681 : Int) * 1099511627776 < ((739941491672 : Int)+1) * 34262195599202736991963701581678961751562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082P03LogArgument / pow2z q11EdgeS005G030082P03LogK)) = N3.frac (739941491672) 1099511627776 := root129_rdn_cert (739941491672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P03LogDown = N3.frac (92492686459) (137438953472) := by simp only [q11EdgeS005G030082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (739941491672 : Int) * 137438953472 = (92492686459 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082P03LogArgument / pow2z q11EdgeS005G030082P03LogK)) = q11EdgeS005G030082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P03LogUp_exact : rup (q11EdgeS005G030082P03LogArgument / pow2z q11EdgeS005G030082P03LogK) = q11EdgeS005G030082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogArgument = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := by simp only [q11EdgeS005G030082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34262195599202736991963701581678961751562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23057527978048501431940275376034310147333681 : Int) * 1 * (34262195599202736991963701581678961751562500 : Int) = (23057527978048501431940275376034310147333681 : Int) * 34262195599202736991963701581678961751562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P03LogArgument / pow2z q11EdgeS005G030082P03LogK) = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34262195599202736991963701581678961751562500 : Nat) := by decide +kernel
  have hInt17 : ((739941491673 : Int)-1) * 34262195599202736991963701581678961751562500 < (23057527978048501431940275376034310147333681 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (23057527978048501431940275376034310147333681 : Int) * 1099511627776 ≤ (739941491673 : Int) * 34262195599202736991963701581678961751562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082P03LogArgument / pow2z q11EdgeS005G030082P03LogK)) = N3.frac (739941491673) 1099511627776 := root129_rup_cert (739941491673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P03LogUp = N3.frac (739941491673) (1099511627776) := by simp only [q11EdgeS005G030082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (739941491673 : Int) * 1099511627776 = (739941491673 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082P03LogArgument / pow2z q11EdgeS005G030082P03LogK)) = q11EdgeS005G030082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P03LogY_exact : logCoordinate q11EdgeS005G030082P03LogDown = q11EdgeS005G030082P03LogY := by
  have hBridge1 : q11EdgeS005G030082P03LogDown = N3.frac (92492686459) (137438953472) := by simp only [q11EdgeS005G030082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((92492686459 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-44946267013 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P03LogDown - (1 : Rat)) = N3.frac (-44946267013) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((92492686459 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (229931639931 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P03LogDown + (1 : Rat)) = N3.frac (229931639931) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-44946267013 : Int) * 137438953472 * (229931639931 : Int) = (-44946267013 : Int) * 137438953472 * (229931639931 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P03LogDown - (1 : Rat)) / (q11EdgeS005G030082P03LogDown + (1 : Rat))) = N3.frac (-44946267013) (229931639931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P03LogDown = ((q11EdgeS005G030082P03LogDown - (1 : Rat)) / (q11EdgeS005G030082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P03LogDown = N3.frac (-44946267013) (229931639931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-44946267013 : Int) * 229931639931 = (-44946267013 : Int) * 229931639931 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P03LogDown = q11EdgeS005G030082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P03LogH0 : Rat := ((7671039654662973633587899286289053852399014494126266020491164043856842308078805837410837362518194894708046506286332 : Rat) / 7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685)
def q11EdgeS005G030082P03LogH1 : Rat := ((48868420688922096304491309529453616495542349833319925416745799415609640434854534146284000063 : Rat) / 143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085)
def q11EdgeS005G030082P03LogH2 : Rat := ((557072806185860468361788307223055764240783377657582617784624849723872 : Rat) / 2709155015783973996206707505662921137026810029057834349498850440056485)
def q11EdgeS005G030082P03LogH3 : Rat := ((1508964718728096275645363085732842446491571435 : Rat) / 10248643295402108764941100529162381890786632777)
def q11EdgeS005G030082P03LogH4 : Rat := ((22212431545206829555996 : Rat) / 193851383151649790177457)
def q11EdgeS005G030082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P03LogP1 : Rat := ((2020166918403891942169 : Rat) / 52868559041359033684761)
def q11EdgeS005G030082P03LogP2 : Rat := ((4081074378213477004196294631233046840424561 : Rat) / 2795084535109666026802118326135195061123627121)
def q11EdgeS005G030082P03LogP3 : Rat := ((8244451450412599242383886879913271976892186142507422962819212809 : Rat) / 147772091770034945247638591217977516565098728857700055427210024003081)
def q11EdgeS005G030082P03LogP4 : Rat := ((16655168080510517948280965435448916810253423990818036588738508999495852799054732042721 : Rat) / 7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641)
def q11EdgeS005G030082P03LogP5 : Rat := ((33646219576703797093350970192958698443625872153358701143016822854327700416335736372930677515942461369401849 : Rat) / 413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801)
def q11EdgeS005G030082P03LogP6 : Rat := ((67970979718210411344451713422289659483745592295911121699007912268947458326570522489693295883057125070273613980773350142429670481 : Rat) / 21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561)
theorem q11EdgeS005G030082P03LogH6_exact : hsum (q11EdgeS005G030082P03LogY ^ 2) 6 0 = q11EdgeS005G030082P03LogH6 := by
  have hBridge1 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge8 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P03LogH5_exact : hsum (q11EdgeS005G030082P03LogY ^ 2) 5 1 = q11EdgeS005G030082P03LogH5 := by
  have hBridge1 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge8 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2020166918403891942169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 52868559041359033684761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH6)) = q11EdgeS005G030082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 5 0 q11EdgeS005G030082P03LogH6 q11EdgeS005G030082P03LogH5 q11EdgeS005G030082P03LogH6_exact hBridge32
theorem q11EdgeS005G030082P03LogH4_exact : hsum (q11EdgeS005G030082P03LogY ^ 2) 4 2 = q11EdgeS005G030082P03LogH4 := by
  have hBridge1 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge8 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogH4 = N3.frac (22212431545206829555996) (193851383151649790177457) := by simp only [q11EdgeS005G030082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (581554149454949370532371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2020166918403891942169 : Int) * (1 : Int) * (581554149454949370532371 : Int) = (2020166918403891942169 : Int) * 52868559041359033684761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH5) = N3.frac (2020166918403891942169) (581554149454949370532371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (581554149454949370532371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (193851383151649790177457 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 581554149454949370532371 + (2020166918403891942169 : Int) * 9) * (193851383151649790177457 : Int) = (22212431545206829555996 : Int) * 9 * 581554149454949370532371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH5)) = N3.frac (22212431545206829555996) (193851383151649790177457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (193851383151649790177457 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (193851383151649790177457 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22212431545206829555996 : Int) * 193851383151649790177457 = (22212431545206829555996 : Int) * 193851383151649790177457 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH5)) = q11EdgeS005G030082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 4 1 q11EdgeS005G030082P03LogH5 q11EdgeS005G030082P03LogH4 q11EdgeS005G030082P03LogH5_exact hBridge32
theorem q11EdgeS005G030082P03LogH3_exact : hsum (q11EdgeS005G030082P03LogY ^ 2) 3 3 = q11EdgeS005G030082P03LogH3 := by
  have hBridge1 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge8 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogH3 = N3.frac (1508964718728096275645363085732842446491571435) (10248643295402108764941100529162381890786632777) := by simp only [q11EdgeS005G030082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P03LogH4 = N3.frac (22212431545206829555996) (193851383151649790177457) := by simp only [q11EdgeS005G030082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (193851383151649790177457 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10248643295402108764941100529162381890786632777 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2020166918403891942169 : Int) * (22212431545206829555996 : Int) * (10248643295402108764941100529162381890786632777 : Int) = (44872819384937880653777295852502176379195324 : Int) * 52868559041359033684761 * 193851383151649790177457 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH4) = N3.frac (44872819384937880653777295852502176379195324) (10248643295402108764941100529162381890786632777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10248643295402108764941100529162381890786632777 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10248643295402108764941100529162381890786632777 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10248643295402108764941100529162381890786632777 + (44872819384937880653777295852502176379195324 : Int) * 7) * (10248643295402108764941100529162381890786632777 : Int) = (1508964718728096275645363085732842446491571435 : Int) * 7 * 10248643295402108764941100529162381890786632777 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH4)) = N3.frac (1508964718728096275645363085732842446491571435) (10248643295402108764941100529162381890786632777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10248643295402108764941100529162381890786632777 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10248643295402108764941100529162381890786632777 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1508964718728096275645363085732842446491571435 : Int) * 10248643295402108764941100529162381890786632777 = (1508964718728096275645363085732842446491571435 : Int) * 10248643295402108764941100529162381890786632777 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH4)) = q11EdgeS005G030082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 3 2 q11EdgeS005G030082P03LogH4 q11EdgeS005G030082P03LogH3 q11EdgeS005G030082P03LogH4_exact hBridge32
theorem q11EdgeS005G030082P03LogH2_exact : hsum (q11EdgeS005G030082P03LogY ^ 2) 2 4 = q11EdgeS005G030082P03LogH2 := by
  have hBridge1 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge8 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogH2 = N3.frac (557072806185860468361788307223055764240783377657582617784624849723872) (2709155015783973996206707505662921137026810029057834349498850440056485) := by simp only [q11EdgeS005G030082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P03LogH3 = N3.frac (1508964718728096275645363085732842446491571435) (10248643295402108764941100529162381890786632777) := by simp only [q11EdgeS005G030082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10248643295402108764941100529162381890786632777 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (541831003156794799241341501132584227405362005811566869899770088011297 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2020166918403891942169 : Int) * (1508964718728096275645363085732842446491571435 : Int) * (541831003156794799241341501132584227405362005811566869899770088011297 : Int) = (3048360605813133824089361218094307367084274369203149576970952342515 : Int) * 52868559041359033684761 * 10248643295402108764941100529162381890786632777 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH3) = N3.frac (3048360605813133824089361218094307367084274369203149576970952342515) (541831003156794799241341501132584227405362005811566869899770088011297) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (541831003156794799241341501132584227405362005811566869899770088011297 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2709155015783973996206707505662921137026810029057834349498850440056485 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 541831003156794799241341501132584227405362005811566869899770088011297 + (3048360605813133824089361218094307367084274369203149576970952342515 : Int) * 5) * (2709155015783973996206707505662921137026810029057834349498850440056485 : Int) = (557072806185860468361788307223055764240783377657582617784624849723872 : Int) * 5 * 541831003156794799241341501132584227405362005811566869899770088011297 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH3)) = N3.frac (557072806185860468361788307223055764240783377657582617784624849723872) (2709155015783973996206707505662921137026810029057834349498850440056485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2709155015783973996206707505662921137026810029057834349498850440056485 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2709155015783973996206707505662921137026810029057834349498850440056485 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (557072806185860468361788307223055764240783377657582617784624849723872 : Int) * 2709155015783973996206707505662921137026810029057834349498850440056485 = (557072806185860468361788307223055764240783377657582617784624849723872 : Int) * 2709155015783973996206707505662921137026810029057834349498850440056485 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH3)) = q11EdgeS005G030082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 2 3 q11EdgeS005G030082P03LogH3 q11EdgeS005G030082P03LogH2 q11EdgeS005G030082P03LogH3_exact hBridge32
theorem q11EdgeS005G030082P03LogH1_exact : hsum (q11EdgeS005G030082P03LogY ^ 2) 1 5 = q11EdgeS005G030082P03LogH1 := by
  have hBridge1 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge8 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogH1 = N3.frac (48868420688922096304491309529453616495542349833319925416745799415609640434854534146284000063) (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085) := by simp only [q11EdgeS005G030082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P03LogH2 = N3.frac (557072806185860468361788307223055764240783377657582617784624849723872) (2709155015783973996206707505662921137026810029057834349498850440056485) := by simp only [q11EdgeS005G030082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2709155015783973996206707505662921137026810029057834349498850440056485 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2020166918403891942169 : Int) * (557072806185860468361788307223055764240783377657582617784624849723872 : Int) * (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 : Int) = (1125380054199098295168412495324320358938792809662349314460470415799494979968530425442758368 : Int) * 52868559041359033684761 * 2709155015783973996206707505662921137026810029057834349498850440056485 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH2) = N3.frac (1125380054199098295168412495324320358938792809662349314460470415799494979968530425442758368) (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 + (1125380054199098295168412495324320358938792809662349314460470415799494979968530425442758368 : Int) * 3) * (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 : Int) = (48868420688922096304491309529453616495542349833319925416745799415609640434854534146284000063 : Int) * 3 * 143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH2)) = N3.frac (48868420688922096304491309529453616495542349833319925416745799415609640434854534146284000063) (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48868420688922096304491309529453616495542349833319925416745799415609640434854534146284000063 : Int) * 143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 = (48868420688922096304491309529453616495542349833319925416745799415609640434854534146284000063 : Int) * 143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH2)) = q11EdgeS005G030082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 1 4 q11EdgeS005G030082P03LogH2 q11EdgeS005G030082P03LogH1 q11EdgeS005G030082P03LogH2_exact hBridge32
theorem q11EdgeS005G030082P03LogH0_exact : hsum (q11EdgeS005G030082P03LogY ^ 2) 0 6 = q11EdgeS005G030082P03LogH0 := by
  have hBridge1 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge8 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P03LogH0 = N3.frac (7671039654662973633587899286289053852399014494126266020491164043856842308078805837410837362518194894708046506286332) (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685) := by simp only [q11EdgeS005G030082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P03LogH1 = N3.frac (48868420688922096304491309529453616495542349833319925416745799415609640434854534146284000063) (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085) := by simp only [q11EdgeS005G030082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2020166918403891942169 : Int) * (48868420688922096304491309529453616495542349833319925416745799415609640434854534146284000063 : Int) * (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 : Int) = (98722366830404749376323884789460195263186908277041222642306845300574016050111346915017461077320888973695188356647 : Int) * 52868559041359033684761 * 143229121904168994027968691102387888409810671070972728306855986999430436364658011162523725085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH1) = N3.frac (98722366830404749376323884789460195263186908277041222642306845300574016050111346915017461077320888973695188356647) (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 + (98722366830404749376323884789460195263186908277041222642306845300574016050111346915017461077320888973695188356647 : Int) * 1) * (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 : Int) = (7671039654662973633587899286289053852399014494126266020491164043856842308078805837410837362518194894708046506286332 : Int) * 1 * 7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH1)) = N3.frac (7671039654662973633587899286289053852399014494126266020491164043856842308078805837410837362518194894708046506286332) (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7671039654662973633587899286289053852399014494126266020491164043856842308078805837410837362518194894708046506286332 : Int) * 7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 = (7671039654662973633587899286289053852399014494126266020491164043856842308078805837410837362518194894708046506286332 : Int) * 7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P03LogY ^ 2) * q11EdgeS005G030082P03LogH1)) = q11EdgeS005G030082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 0 5 q11EdgeS005G030082P03LogH1 q11EdgeS005G030082P03LogH0 q11EdgeS005G030082P03LogH1_exact hBridge32
theorem q11EdgeS005G030082P03LogP0_exact : (q11EdgeS005G030082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P03LogP0 := by
  have hBridge1 : q11EdgeS005G030082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P03LogP1_exact : (q11EdgeS005G030082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P03LogP1 := by
  have hBridge1 : q11EdgeS005G030082P03LogP1 = N3.frac (2020166918403891942169) (52868559041359033684761) := by simp only [q11EdgeS005G030082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge10 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2020166918403891942169 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 1 * 52868559041359033684761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P03LogP0 * (q11EdgeS005G030082P03LogY ^ 2)) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2020166918403891942169 : Int) * 52868559041359033684761 = (2020166918403891942169 : Int) * 52868559041359033684761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P03LogP0 * (q11EdgeS005G030082P03LogY ^ 2)) = q11EdgeS005G030082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 0 q11EdgeS005G030082P03LogP0 q11EdgeS005G030082P03LogP1 q11EdgeS005G030082P03LogP0_exact hBridge19
theorem q11EdgeS005G030082P03LogP2_exact : (q11EdgeS005G030082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P03LogP2 := by
  have hBridge1 : q11EdgeS005G030082P03LogP2 = N3.frac (4081074378213477004196294631233046840424561) (2795084535109666026802118326135195061123627121) := by simp only [q11EdgeS005G030082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P03LogP1 = N3.frac (2020166918403891942169) (52868559041359033684761) := by simp only [q11EdgeS005G030082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge10 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge9.trans hBridge8
  have hInt11 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2795084535109666026802118326135195061123627121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2020166918403891942169 : Int) * (2020166918403891942169 : Int) * (2795084535109666026802118326135195061123627121 : Int) = (4081074378213477004196294631233046840424561 : Int) * 52868559041359033684761 * 52868559041359033684761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P03LogP1 * (q11EdgeS005G030082P03LogY ^ 2)) = N3.frac (4081074378213477004196294631233046840424561) (2795084535109666026802118326135195061123627121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2795084535109666026802118326135195061123627121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2795084535109666026802118326135195061123627121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4081074378213477004196294631233046840424561 : Int) * 2795084535109666026802118326135195061123627121 = (4081074378213477004196294631233046840424561 : Int) * 2795084535109666026802118326135195061123627121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P03LogP1 * (q11EdgeS005G030082P03LogY ^ 2)) = q11EdgeS005G030082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 1 q11EdgeS005G030082P03LogP1 q11EdgeS005G030082P03LogP2 q11EdgeS005G030082P03LogP1_exact hBridge19
theorem q11EdgeS005G030082P03LogP3_exact : (q11EdgeS005G030082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P03LogP3 := by
  have hBridge1 : q11EdgeS005G030082P03LogP3 = N3.frac (8244451450412599242383886879913271976892186142507422962819212809) (147772091770034945247638591217977516565098728857700055427210024003081) := by simp only [q11EdgeS005G030082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P03LogP2 = N3.frac (4081074378213477004196294631233046840424561) (2795084535109666026802118326135195061123627121) := by simp only [q11EdgeS005G030082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge10 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge9.trans hBridge8
  have hInt11 : (2795084535109666026802118326135195061123627121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (147772091770034945247638591217977516565098728857700055427210024003081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4081074378213477004196294631233046840424561 : Int) * (2020166918403891942169 : Int) * (147772091770034945247638591217977516565098728857700055427210024003081 : Int) = (8244451450412599242383886879913271976892186142507422962819212809 : Int) * 2795084535109666026802118326135195061123627121 * 52868559041359033684761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P03LogP2 * (q11EdgeS005G030082P03LogY ^ 2)) = N3.frac (8244451450412599242383886879913271976892186142507422962819212809) (147772091770034945247638591217977516565098728857700055427210024003081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147772091770034945247638591217977516565098728857700055427210024003081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (147772091770034945247638591217977516565098728857700055427210024003081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8244451450412599242383886879913271976892186142507422962819212809 : Int) * 147772091770034945247638591217977516565098728857700055427210024003081 = (8244451450412599242383886879913271976892186142507422962819212809 : Int) * 147772091770034945247638591217977516565098728857700055427210024003081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P03LogP2 * (q11EdgeS005G030082P03LogY ^ 2)) = q11EdgeS005G030082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 2 q11EdgeS005G030082P03LogP2 q11EdgeS005G030082P03LogP3 q11EdgeS005G030082P03LogP2_exact hBridge19
theorem q11EdgeS005G030082P03LogP4_exact : (q11EdgeS005G030082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P03LogP4 := by
  have hBridge1 : q11EdgeS005G030082P03LogP4 = N3.frac (16655168080510517948280965435448916810253423990818036588738508999495852799054732042721) (7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641) := by simp only [q11EdgeS005G030082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P03LogP3 = N3.frac (8244451450412599242383886879913271976892186142507422962819212809) (147772091770034945247638591217977516565098728857700055427210024003081) := by simp only [q11EdgeS005G030082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge10 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge9.trans hBridge8
  have hInt11 : (147772091770034945247638591217977516565098728857700055427210024003081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8244451450412599242383886879913271976892186142507422962819212809 : Int) * (2020166918403891942169 : Int) * (7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641 : Int) = (16655168080510517948280965435448916810253423990818036588738508999495852799054732042721 : Int) * 147772091770034945247638591217977516565098728857700055427210024003081 * 52868559041359033684761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P03LogP3 * (q11EdgeS005G030082P03LogY ^ 2)) = N3.frac (16655168080510517948280965435448916810253423990818036588738508999495852799054732042721) (7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16655168080510517948280965435448916810253423990818036588738508999495852799054732042721 : Int) * 7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641 = (16655168080510517948280965435448916810253423990818036588738508999495852799054732042721 : Int) * 7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P03LogP3 * (q11EdgeS005G030082P03LogY ^ 2)) = q11EdgeS005G030082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 3 q11EdgeS005G030082P03LogP3 q11EdgeS005G030082P03LogP4 q11EdgeS005G030082P03LogP3_exact hBridge19
theorem q11EdgeS005G030082P03LogP5_exact : (q11EdgeS005G030082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P03LogP5 := by
  have hBridge1 : q11EdgeS005G030082P03LogP5 = N3.frac (33646219576703797093350970192958698443625872153358701143016822854327700416335736372930677515942461369401849) (413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801) := by simp only [q11EdgeS005G030082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P03LogP4 = N3.frac (16655168080510517948280965435448916810253423990818036588738508999495852799054732042721) (7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641) := by simp only [q11EdgeS005G030082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge10 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge9.trans hBridge8
  have hInt11 : (7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16655168080510517948280965435448916810253423990818036588738508999495852799054732042721 : Int) * (2020166918403891942169 : Int) * (413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801 : Int) = (33646219576703797093350970192958698443625872153358701143016822854327700416335736372930677515942461369401849 : Int) * 7812497558409217856071019514675703004171491149325785180373962927241660165344982427046748641 * 52868559041359033684761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P03LogP4 * (q11EdgeS005G030082P03LogY ^ 2)) = N3.frac (33646219576703797093350970192958698443625872153358701143016822854327700416335736372930677515942461369401849) (413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33646219576703797093350970192958698443625872153358701143016822854327700416335736372930677515942461369401849 : Int) * 413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801 = (33646219576703797093350970192958698443625872153358701143016822854327700416335736372930677515942461369401849 : Int) * 413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P03LogP4 * (q11EdgeS005G030082P03LogY ^ 2)) = q11EdgeS005G030082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 4 q11EdgeS005G030082P03LogP4 q11EdgeS005G030082P03LogP5 q11EdgeS005G030082P03LogP4_exact hBridge19
theorem q11EdgeS005G030082P03LogP6_exact : (q11EdgeS005G030082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P03LogP6 := by
  have hBridge1 : q11EdgeS005G030082P03LogP6 = N3.frac (67970979718210411344451713422289659483745592295911121699007912268947458326570522489693295883057125070273613980773350142429670481) (21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561) := by simp only [q11EdgeS005G030082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P03LogP5 = N3.frac (33646219576703797093350970192958698443625872153358701143016822854327700416335736372930677515942461369401849) (413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801) := by simp only [q11EdgeS005G030082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge10 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge9.trans hBridge8
  have hInt11 : (413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33646219576703797093350970192958698443625872153358701143016822854327700416335736372930677515942461369401849 : Int) * (2020166918403891942169 : Int) * (21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561 : Int) = (67970979718210411344451713422289659483745592295911121699007912268947458326570522489693295883057125070273613980773350142429670481 : Int) * 413035488427231030047904112809068744934681504682684988973574029012160088656110608572499267351320400312782799159801 * 52868559041359033684761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P03LogP5 * (q11EdgeS005G030082P03LogY ^ 2)) = N3.frac (67970979718210411344451713422289659483745592295911121699007912268947458326570522489693295883057125070273613980773350142429670481) (21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67970979718210411344451713422289659483745592295911121699007912268947458326570522489693295883057125070273613980773350142429670481 : Int) * 21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561 = (67970979718210411344451713422289659483745592295911121699007912268947458326570522489693295883057125070273613980773350142429670481 : Int) * 21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P03LogP5 * (q11EdgeS005G030082P03LogY ^ 2)) = q11EdgeS005G030082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03LogY ^ 2) 5 q11EdgeS005G030082P03LogP5 q11EdgeS005G030082P03LogP6 q11EdgeS005G030082P03LogP5_exact hBridge19
def q11EdgeS005G030082P03LogPositive : QI := ⟨((-435461875791 : Rat) / 1099511627776), ((-217730936503 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082P03LogPositive_exact : logPos q11EdgeS005G030082P03LogArgument q11EdgeS005G030082P03LogK = q11EdgeS005G030082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P03LogArgument q11EdgeS005G030082P03LogK q11EdgeS005G030082P03LogDown q11EdgeS005G030082P03LogUp q11EdgeS005G030082P03LogY q11EdgeS005G030082P03LogH0 q11EdgeS005G030082P03LogP6 q11EdgeS005G030082P03LogPositive
    q11EdgeS005G030082P03LogDown_exact q11EdgeS005G030082P03LogUp_exact q11EdgeS005G030082P03LogY_exact q11EdgeS005G030082P03LogH0_exact q11EdgeS005G030082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P03LogDown = N3.frac (92492686459) (137438953472) := by simp only [q11EdgeS005G030082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P03LogUp = N3.frac (739941491673) (1099511627776) := by simp only [q11EdgeS005G030082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P03LogY = N3.frac (-44946267013) (229931639931) := by simp only [q11EdgeS005G030082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P03LogH0 = N3.frac (7671039654662973633587899286289053852399014494126266020491164043856842308078805837410837362518194894708046506286332) (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685) := by simp only [q11EdgeS005G030082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P03LogP6 = N3.frac (67970979718210411344451713422289659483745592295911121699007912268947458326570522489693295883057125070273613980773350142429670481) (21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561) := by simp only [q11EdgeS005G030082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (92492686459 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (229931639931 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-44946267013 : Int) * 1 < (0 : Int) * 229931639931 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G030082P03LogY) = N3.frac (44946267013) (229931639931) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-44946267013) (229931639931))
  have hInt18 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-44946267013 : Int) * (7671039654662973633587899286289053852399014494126266020491164043856842308078805837410837362518194894708046506286332 : Int) * (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 : Int) = (-344784596585793323459820546527299944349062396071056272693664788522374476725945214214450560675659465808321278951167261104366316 : Int) * 229931639931 * 7572317287832568884211575401499593657135827585849224797848857198556268292028694490495819901440874005734351317929685 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0) = N3.frac (-344784596585793323459820546527299944349062396071056272693664788522374476725945214214450560675659465808321278951167261104366316) (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-344784596585793323459820546527299944349062396071056272693664788522374476725945214214450560675659465808321278951167261104366316 : Int) * (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 : Int) = (-689569193171586646919641093054599888698124792142112545387329577044748953451890428428901121351318931616642557902334522208732632 : Int) * 1 * 1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) = N3.frac (-689569193171586646919641093054599888698124792142112545387329577044748953451890428428901121351318931616642557902334522208732632) (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5020923203526337597324235763950621336209467411069578312583345055264621369847455187032429218398201711542881207916818525126595375331115768853603053291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44946267013 : Int) * (67970979718210411344451713422289659483745592295911121699007912268947458326570522489693295883057125070273613980773350142429670481 : Int) * (5020923203526337597324235763950621336209467411069578312583345055264621369847455187032429218398201711542881207916818525126595375331115768853603053291 : Int) = (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253 : Int) * 229931639931 * 21836591106091629597581951775683311825774025388798105664842012809279837492951226608247842073267092839412229712432192347623044167897492561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) = N3.frac (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253) (5020923203526337597324235763950621336209467411069578312583345055264621369847455187032429218398201711542881207916818525126595375331115768853603053291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (229931639931 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-44946267013 : Int) * (-44946267013 : Int) * (52868559041359033684761 : Int) = (2020166918403891942169 : Int) * 229931639931 * 229931639931 := by decide +kernel
  have hBridge37 : (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) = N3.frac (2020166918403891942169) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G030082P03LogY ^ 2) = (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogY) := pow_two q11EdgeS005G030082P03LogY
  have hBridge39 : (q11EdgeS005G030082P03LogY ^ 2) = N3.frac (2020166918403891942169) (52868559041359033684761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 52868559041359033684761 - (2020166918403891942169 : Int) * 1) * (52868559041359033684761 : Int) = (50848392122955141742592 : Int) * 1 * 52868559041359033684761 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2)) = N3.frac (50848392122955141742592) (52868559041359033684761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5020923203526337597324235763950621336209467411069578312583345055264621369847455187032429218398201711542881207916818525126595375331115768853603053291 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (52868559041359033684761 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4829068098346045907849161787398597325133745280619150679777975081514984213210429072050170955909948312867606264197664529171678244242377024452534730752 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (50848392122955141742592 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253 : Int) * 52868559041359033684761 * (4829068098346045907849161787398597325133745280619150679777975081514984213210429072050170955909948312867606264197664529171678244242377024452534730752 : Int) = (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253 : Int) * 5020923203526337597324235763950621336209467411069578312583345055264621369847455187032429218398201711542881207916818525126595375331115768853603053291 * (50848392122955141742592 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))) = N3.frac (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253) (4829068098346045907849161787398597325133745280619150679777975081514984213210429072050170955909948312867606264197664529171678244242377024452534730752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4829068098346045907849161787398597325133745280619150679777975081514984213210429072050170955909948312867606264197664529171678244242377024452534730752 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253 : Int) * (2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376 : Int) = (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253 : Int) * 1 * 4829068098346045907849161787398597325133745280619150679777975081514984213210429072050170955909948312867606264197664529171678244242377024452534730752 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2)))) = N3.frac (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253) (2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G030082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G030082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G030082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G030082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((739941491673 : Int) * 137438953472 - (92492686459 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G030082P03LogUp - q11EdgeS005G030082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (739941491672 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (92492686459 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (739941491672 : Int) = (1 : Int) * 1099511627776 * (92492686459 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P03LogUp - q11EdgeS005G030082P03LogDown) / q11EdgeS005G030082P03LogDown) = N3.frac (1) (739941491672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-689569193171586646919641093054599888698124792142112545387329577044748953451890428428901121351318931616642557902334522208732632 : Int) * 2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376 - (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253 : Int) * 1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735) * (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) = (-52595227263475257653653209264754001694424069878426750684441761923690996397168702878596908402042599393796912819005296193583654095910945823027099872131 : Int) * 1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 * 2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) = N3.frac (-52595227263475257653653209264754001694424069878426750684441761923690996397168702878596908402042599393796912819005296193583654095910945823027099872131) (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G030082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-52595227263475257653653209264754001694424069878426750684441761923690996397168702878596908402042599393796912819005296193583654095910945823027099872131 : Int) * 1 + (0 : Int) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680) * (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) = (-52595227263475257653653209264754001694424069878426750684441761923690996397168702878596908402042599393796912819005296193583654095910945823027099872131 : Int) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) + ((q11EdgeS005G030082P03LogK : Rat) * L2.lo)) = N3.frac (-52595227263475257653653209264754001694424069878426750684441761923690996397168702878596908402042599393796912819005296193583654095910945823027099872131) (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-689569193171586646919641093054599888698124792142112545387329577044748953451890428428901121351318931616642557902334522208732632 : Int) * 2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376 + (3055041803549892646804291027563587060985277124693856983999947842039791130413728856396676417235899166140654242948328843736185550012630143253 : Int) * 1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735) * (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) = (-52595226927420659263165018116281988662429493170046266968117493683696733772791678533086734198408193497848004543533329469267481284930535321637784114301 : Int) * 1741115332069204716099290386039861326215366577229180947074459696738277253965774139108688363238726949972448496472063635796251735 * 2414534049173022953924580893699298662566872640309575339888987540757492106605214536025085477954974156433803132098832264585839122121188512226267365376 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) = N3.frac (-52595226927420659263165018116281988662429493170046266968117493683696733772791678533086734198408193497848004543533329469267481284930535321637784114301) (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (739941491672 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-52595226927420659263165018116281988662429493170046266968117493683696733772791678533086734198408193497848004543533329469267481284930535321637784114301 : Int) * 739941491672 + (1 : Int) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680) * (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) = (-52595226927241186461329784173936978656905131105682982482473074712547507102207015044834805728869128591218418122153997603826076052289517174728785908861 : Int) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 * 739941491672 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) + ((q11EdgeS005G030082P03LogUp - q11EdgeS005G030082P03LogDown) / q11EdgeS005G030082P03LogDown)) = N3.frac (-52595226927241186461329784173936978656905131105682982482473074712547507102207015044834805728869128591218418122153997603826076052289517174728785908861) (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G030082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-52595226927241186461329784173936978656905131105682982482473074712547507102207015044834805728869128591218418122153997603826076052289517174728785908861 : Int) * 1 + (0 : Int) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680) * (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Int) = (-52595226927241186461329784173936978656905131105682982482473074712547507102207015044834805728869128591218418122153997603826076052289517174728785908861 : Int) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) + ((q11EdgeS005G030082P03LogUp - q11EdgeS005G030082P03LogDown) / q11EdgeS005G030082P03LogDown)) + ((q11EdgeS005G030082P03LogK : Rat) * L2.hi)) = N3.frac (-52595226927241186461329784173936978656905131105682982482473074712547507102207015044834805728869128591218418122153997603826076052289517174728785908861) (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Nat) := by decide +kernel
  have hInt114 : (-435461875791 : Int) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 ≤ (-52595227263475257653653209264754001694424069878426750684441761923690996397168702878596908402042599393796912819005296193583654095910945823027099872131 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-52595227263475257653653209264754001694424069878426750684441761923690996397168702878596908402042599393796912819005296193583654095910945823027099872131 : Int) * 1099511627776 < ((-435461875791 : Int)+1) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) + ((q11EdgeS005G030082P03LogK : Rat) * L2.lo))) = N3.frac (-435461875791) 1099511627776 := root129_rdn_cert (-435461875791 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 : Nat) := by decide +kernel
  have hInt118 : ((-435461873006 : Int)-1) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 < (-52595226927241186461329784173936978656905131105682982482473074712547507102207015044834805728869128591218418122153997603826076052289517174728785908861 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-52595226927241186461329784173936978656905131105682982482473074712547507102207015044834805728869128591218418122153997603826076052289517174728785908861 : Int) * 1099511627776 ≤ (-435461873006 : Int) * 132799372704516262465851949153461426441177995217026643693894314741662065863286799481379701287523578603859172265435774552221151716665368172444705095680 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) + ((q11EdgeS005G030082P03LogUp - q11EdgeS005G030082P03LogDown) / q11EdgeS005G030082P03LogDown)) + ((q11EdgeS005G030082P03LogK : Rat) * L2.hi))) = N3.frac (-435461873006) 1099511627776 := root129_rup_cert (-435461873006 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G030082P03LogPositive.lo = N3.frac (-435461875791) (1099511627776) := by simp only [q11EdgeS005G030082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G030082P03LogPositive.hi = N3.frac (-217730936503) (549755813888) := by simp only [q11EdgeS005G030082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-435461875791 : Int) * 1099511627776 = (-435461875791 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) + ((q11EdgeS005G030082P03LogK : Rat) * L2.lo))) = q11EdgeS005G030082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-435461873006 : Int) * 549755813888 = (-217730936503 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G030082P03LogY * q11EdgeS005G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P03LogY) * q11EdgeS005G030082P03LogP6) / ((1 : Rat) - (q11EdgeS005G030082P03LogY ^ 2))))) + ((q11EdgeS005G030082P03LogUp - q11EdgeS005G030082P03LogDown) / q11EdgeS005G030082P03LogDown)) + ((q11EdgeS005G030082P03LogK : Rat) * L2.hi))) = q11EdgeS005G030082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G030082P03LogValue : QI := ⟨((-435461875791 : Rat) / 1099511627776), ((-217730936503 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082P03LogValue_exact : logI q11EdgeS005G030082P03LogArgument = q11EdgeS005G030082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P03LogArgument q11EdgeS005G030082P03LogK q11EdgeS005G030082P03LogPositive q11EdgeS005G030082P03LogValue q11EdgeS005G030082P03LogK_exact q11EdgeS005G030082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P03LogArgument = N3.frac (23057527978048501431940275376034310147333681) (34262195599202736991963701581678961751562500) := by simp only [q11EdgeS005G030082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (34262195599202736991963701581678961751562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 34262195599202736991963701581678961751562500 < (23057527978048501431940275376034310147333681 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P03LogPositive.lo = N3.frac (-435461875791) (1099511627776) := by simp only [q11EdgeS005G030082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P03LogPositive.hi = N3.frac (-217730936503) (549755813888) := by simp only [q11EdgeS005G030082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P03LogValue.lo = N3.frac (-435461875791) (1099511627776) := by simp only [q11EdgeS005G030082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P03LogValue.hi = N3.frac (-217730936503) (549755813888) := by simp only [q11EdgeS005G030082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-435461875791 : Int) * 1099511627776 = (-435461875791 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P03LogPositive.lo = q11EdgeS005G030082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-217730936503 : Int) * 549755813888 = (-217730936503 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P03LogPositive.hi = q11EdgeS005G030082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P03AtanMagnitude : Rat := ((1246203941890236875347 : Rat) / 1004451735193750000000)
def q11EdgeS005G030082P03AtanReduced : Rat := ((1004451735193750000000 : Rat) / 1246203941890236875347)
def q11EdgeS005G030082P03AtanRatio : Rat := ((279195115104289373959 : Rat) / 7998170973142197501388)
def q11EdgeS005G030082P03AtanDown : Rat := ((4797632429 : Rat) / 137438953472)
def q11EdgeS005G030082P03AtanUp : Rat := ((38381059433 : Rat) / 1099511627776)
def q11EdgeS005G030082P03AtanIndex : Nat := 3
theorem q11EdgeS005G030082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P03AtanArgument = q11EdgeS005G030082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P03AtanArgument = N3.frac (-1246203941890236875347) (1004451735193750000000) := by simp only [q11EdgeS005G030082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1004451735193750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1246203941890236875347 : Int) * 1 < (0 : Int) * 1004451735193750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P03AtanArgument) = N3.frac (1246203941890236875347) (1004451735193750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1246203941890236875347) (1004451735193750000000))
  have hBridge8 : q11EdgeS005G030082P03AtanMagnitude = N3.frac (1246203941890236875347) (1004451735193750000000) := by simp only [q11EdgeS005G030082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1004451735193750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1004451735193750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1246203941890236875347 : Int) * 1004451735193750000000 = (1246203941890236875347 : Int) * 1004451735193750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P03AtanArgument) = q11EdgeS005G030082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P03AtanMagnitude = q11EdgeS005G030082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P03AtanMagnitude = N3.frac (1246203941890236875347) (1004451735193750000000) := by simp only [q11EdgeS005G030082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1004451735193750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1004451735193750000000 < (1246203941890236875347 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1004451735193750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1004451735193750000000 * (1246203941890236875347 : Int) = (1004451735193750000000 : Int) * 1 * (1246203941890236875347 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082P03AtanMagnitude) = N3.frac (1004451735193750000000) (1246203941890236875347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082P03AtanReduced = N3.frac (1004451735193750000000) (1246203941890236875347) := by simp only [q11EdgeS005G030082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1004451735193750000000 : Int) * 1246203941890236875347 = (1004451735193750000000 : Int) * 1246203941890236875347 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082P03AtanMagnitude) = q11EdgeS005G030082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082P03AtanIndex_exact : atIdx q11EdgeS005G030082P03AtanReduced = q11EdgeS005G030082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P03AtanReduced = N3.frac (1004451735193750000000) (1246203941890236875347) := by simp only [q11EdgeS005G030082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1246203941890236875347 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1246203941890236875347 ≤ (1004451735193750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1246203941890236875347 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1246203941890236875347 ≤ (1004451735193750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1246203941890236875347 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1246203941890236875347 ≤ (1004451735193750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G030082P03AtanIndex]
theorem q11EdgeS005G030082P03AtanRatio_exact : (q11EdgeS005G030082P03AtanReduced - (q11EdgeS005G030082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P03AtanReduced * ((q11EdgeS005G030082P03AtanIndex : Rat) / 4)) = q11EdgeS005G030082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P03AtanReduced = N3.frac (1004451735193750000000) (1246203941890236875347) := by simp only [q11EdgeS005G030082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G030082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G030082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4984815767560947501388 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1004451735193750000000 : Int) * 4 - (3 : Int) * 1246203941890236875347) * (4984815767560947501388 : Int) = (279195115104289373959 : Int) * 1246203941890236875347 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P03AtanReduced - ((q11EdgeS005G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (279195115104289373959) (4984815767560947501388) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1004451735193750000000 : Int) * (3 : Int) * (1246203941890236875347 : Int) = (753338801395312500000 : Int) * 1246203941890236875347 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P03AtanReduced * ((q11EdgeS005G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (753338801395312500000) (1246203941890236875347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1246203941890236875347 + (753338801395312500000 : Int) * 1) * (1246203941890236875347 : Int) = (1999542743285549375347 : Int) * 1 * 1246203941890236875347 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P03AtanReduced * ((q11EdgeS005G030082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1999542743285549375347) (1246203941890236875347) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4984815767560947501388 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1246203941890236875347 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7998170973142197501388 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1999542743285549375347 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (279195115104289373959 : Int) * 1246203941890236875347 * (7998170973142197501388 : Int) = (279195115104289373959 : Int) * 4984815767560947501388 * (1999542743285549375347 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P03AtanReduced - ((q11EdgeS005G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P03AtanReduced * ((q11EdgeS005G030082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (279195115104289373959) (7998170973142197501388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P03AtanRatio = N3.frac (279195115104289373959) (7998170973142197501388) := by simp only [q11EdgeS005G030082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (7998170973142197501388 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (7998170973142197501388 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (279195115104289373959 : Int) * 7998170973142197501388 = (279195115104289373959 : Int) * 7998170973142197501388 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P03AtanReduced - ((q11EdgeS005G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P03AtanReduced * ((q11EdgeS005G030082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P03AtanDown_exact : rdn q11EdgeS005G030082P03AtanRatio = q11EdgeS005G030082P03AtanDown := by
  have hBridge1 : q11EdgeS005G030082P03AtanRatio = N3.frac (279195115104289373959) (7998170973142197501388) := by simp only [q11EdgeS005G030082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7998170973142197501388 : Nat) := by decide +kernel
  have hInt3 : (38381059432 : Int) * 7998170973142197501388 ≤ (279195115104289373959 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (279195115104289373959 : Int) * 1099511627776 < ((38381059432 : Int)+1) * 7998170973142197501388 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P03AtanRatio) = N3.frac (38381059432) 1099511627776 := root129_rdn_cert (38381059432 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38381059432 : Int) * 137438953472 = (4797632429 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P03AtanRatio) = q11EdgeS005G030082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P03AtanUp_exact : rup q11EdgeS005G030082P03AtanRatio = q11EdgeS005G030082P03AtanUp := by
  have hBridge1 : q11EdgeS005G030082P03AtanRatio = N3.frac (279195115104289373959) (7998170973142197501388) := by simp only [q11EdgeS005G030082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7998170973142197501388 : Nat) := by decide +kernel
  have hInt3 : ((38381059433 : Int)-1) * 7998170973142197501388 < (279195115104289373959 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (279195115104289373959 : Int) * 1099511627776 ≤ (38381059433 : Int) * 7998170973142197501388 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P03AtanRatio) = N3.frac (38381059433) 1099511627776 := root129_rup_cert (38381059433 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P03AtanUp = N3.frac (38381059433) (1099511627776) := by simp only [q11EdgeS005G030082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38381059433 : Int) * 1099511627776 = (38381059433 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P03AtanRatio) = q11EdgeS005G030082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P03AtanH0 : Rat := ((8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G030082P03AtanH1 : Rat := ((146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G030082P03AtanH2 : Rat := ((4666749253919036446028626682749821122653157302609335274129458027266077 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G030082P03AtanH3 : Rat := ((35290935398301708532334611736045498562721651759 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G030082P03AtanH4 : Rat := ((207576969753950257442255 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G030082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P03AtanP1 : Rat := ((23017276923792440041 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G030082P03AtanP2 : Rat := ((529795036986547971666768908904580081681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G030082P03AtanP3 : Rat := ((12194439079170232890509194444019361515591407052578074988921 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G030082P03AtanP4 : Rat := ((280682781215577733303122528593381319734112073292613849842247472870004631785761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G030082P03AtanP5 : Rat := ((6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G030082P03AtanP6 : Rat := ((148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G030082P03AtanH6_exact : hsum (-q11EdgeS005G030082P03AtanDown ^ 2) 6 0 = q11EdgeS005G030082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge8 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (-23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P03AtanH5_exact : hsum (-q11EdgeS005G030082P03AtanDown ^ 2) 5 1 = q11EdgeS005G030082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge8 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (-23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-23017276923792440041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH6)) = q11EdgeS005G030082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P03AtanDown ^ 2) 5 0 q11EdgeS005G030082P03AtanH6 q11EdgeS005G030082P03AtanH5 q11EdgeS005G030082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ceca859b1b625a82 : q11EdgeS005G030082P03AtanH4 = N3.frac (207576969753950257442255) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanH4_exact : hsum (-q11EdgeS005G030082P03AtanDown ^ 2) 4 2 = q11EdgeS005G030082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge8 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (-23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P03AtanH4 = N3.frac (207576969753950257442255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ceca859b1b625a82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23017276923792440041 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-23017276923792440041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH5) = N3.frac (-23017276923792440041) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-23017276923792440041 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207576969753950257442255 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH5)) = N3.frac (207576969753950257442255) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207576969753950257442255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207576969753950257442255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH5)) = q11EdgeS005G030082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P03AtanDown ^ 2) 4 1 q11EdgeS005G030082P03AtanH5 q11EdgeS005G030082P03AtanH4 q11EdgeS005G030082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8f51ea1bb52a86fe : q11EdgeS005G030082P03AtanH3 = N3.frac (35290935398301708532334611736045498562721651759) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanH3_exact : hsum (-q11EdgeS005G030082P03AtanDown ^ 2) 3 3 = q11EdgeS005G030082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge8 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (-23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P03AtanH3 = N3.frac (35290935398301708532334611736045498562721651759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8f51ea1bb52a86fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P03AtanH4 = N3.frac (207576969753950257442255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ceca859b1b625a82
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23017276923792440041 : Int) * (207576969753950257442255 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-4777856595828360551138001118500866107332455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH4) = N3.frac (-4777856595828360551138001118500866107332455) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-4777856595828360551138001118500866107332455 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35290935398301708532334611736045498562721651759 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH4)) = N3.frac (35290935398301708532334611736045498562721651759) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35290935398301708532334611736045498562721651759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35290935398301708532334611736045498562721651759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH4)) = q11EdgeS005G030082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P03AtanDown ^ 2) 3 2 q11EdgeS005G030082P03AtanH4 q11EdgeS005G030082P03AtanH3 q11EdgeS005G030082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a51bc43e74469dc : q11EdgeS005G030082P03AtanH2 = N3.frac (4666749253919036446028626682749821122653157302609335274129458027266077) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanH2_exact : hsum (-q11EdgeS005G030082P03AtanDown ^ 2) 2 4 = q11EdgeS005G030082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge8 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (-23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P03AtanH2 = N3.frac (4666749253919036446028626682749821122653157302609335274129458027266077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4a51bc43e74469dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P03AtanH3 = N3.frac (35290935398301708532334611736045498562721651759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_8f51ea1bb52a86fe
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23017276923792440041 : Int) * (35290935398301708532334611736045498562721651759 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-812301232962379679486736215265978310895593719163781644348489682119 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH3) = N3.frac (-812301232962379679486736215265978310895593719163781644348489682119) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-812301232962379679486736215265978310895593719163781644348489682119 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666749253919036446028626682749821122653157302609335274129458027266077 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH3)) = N3.frac (4666749253919036446028626682749821122653157302609335274129458027266077) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666749253919036446028626682749821122653157302609335274129458027266077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666749253919036446028626682749821122653157302609335274129458027266077 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH3)) = q11EdgeS005G030082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P03AtanDown ^ 2) 2 3 q11EdgeS005G030082P03AtanH3 q11EdgeS005G030082P03AtanH2 q11EdgeS005G030082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2779fbec1311dc74 : q11EdgeS005G030082P03AtanH1 = N3.frac (146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanH1_exact : hsum (-q11EdgeS005G030082P03AtanDown ^ 2) 1 5 = q11EdgeS005G030082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge8 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (-23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P03AtanH1 = N3.frac (146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2779fbec1311dc74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P03AtanH2 = N3.frac (4666749253919036446028626682749821122653157302609335274129458027266077) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4a51bc43e74469dc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23017276923792440041 : Int) * (4666749253919036446028626682749821122653157302609335274129458027266077 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-107415859911356223869682964594210919124474432357616714491249044217102472871275580175789157 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH2) = N3.frac (-107415859911356223869682964594210919124474432357616714491249044217102472871275580175789157) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-107415859911356223869682964594210919124474432357616714491249044217102472871275580175789157 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH2)) = N3.frac (146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH2)) = q11EdgeS005G030082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P03AtanDown ^ 2) 1 4 q11EdgeS005G030082P03AtanH2 q11EdgeS005G030082P03AtanH1 q11EdgeS005G030082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a8d464cdefd3b4a1 : q11EdgeS005G030082P03AtanH0 = N3.frac (8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanH0_exact : hsum (-q11EdgeS005G030082P03AtanDown ^ 2) 0 6 = q11EdgeS005G030082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge8 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (-23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P03AtanH0 = N3.frac (8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a8d464cdefd3b4a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P03AtanH1 = N3.frac (146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2779fbec1311dc74
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23017276923792440041 : Int) * (146941118681734358128633740167457775081778400235402156378305139643552297603794592897438208923 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3382184420189330449083158293782167206299025995689753075466256643021741281749096788429179381013044827002908685843 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH1) = N3.frac (-3382184420189330449083158293782167206299025995689753075466256643021741281749096788429179381013044827002908685843) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3382184420189330449083158293782167206299025995689753075466256643021741281749096788429179381013044827002908685843 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH1)) = N3.frac (8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P03AtanDown ^ 2)) * q11EdgeS005G030082P03AtanH1)) = q11EdgeS005G030082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P03AtanDown ^ 2) 0 5 q11EdgeS005G030082P03AtanH1 q11EdgeS005G030082P03AtanH0 q11EdgeS005G030082P03AtanH1_exact hBridge33
theorem q11EdgeS005G030082P03AtanP0_exact : (q11EdgeS005G030082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_485ae4deacfbe3da : q11EdgeS005G030082P03AtanP1 = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanP1_exact : (q11EdgeS005G030082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P03AtanP1 = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_485ae4deacfbe3da
  have hBridge2 : q11EdgeS005G030082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge10 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23017276923792440041 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P03AtanP0 * (q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23017276923792440041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (23017276923792440041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P03AtanP0 * (q11EdgeS005G030082P03AtanDown ^ 2)) = q11EdgeS005G030082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03AtanDown ^ 2) 0 q11EdgeS005G030082P03AtanP0 q11EdgeS005G030082P03AtanP1 q11EdgeS005G030082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5ac23c7d6ce9c8a7 : q11EdgeS005G030082P03AtanP2 = N3.frac (529795036986547971666768908904580081681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanP2_exact : (q11EdgeS005G030082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P03AtanP2 = N3.frac (529795036986547971666768908904580081681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5ac23c7d6ce9c8a7
  have hBridge2 : q11EdgeS005G030082P03AtanP1 = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_485ae4deacfbe3da
  have hBridge3 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge10 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23017276923792440041 : Int) * (23017276923792440041 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (529795036986547971666768908904580081681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P03AtanP1 * (q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (529795036986547971666768908904580081681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (529795036986547971666768908904580081681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (529795036986547971666768908904580081681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P03AtanP1 * (q11EdgeS005G030082P03AtanDown ^ 2)) = q11EdgeS005G030082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03AtanDown ^ 2) 1 q11EdgeS005G030082P03AtanP1 q11EdgeS005G030082P03AtanP2 q11EdgeS005G030082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9259181a18489895 : q11EdgeS005G030082P03AtanP3 = N3.frac (12194439079170232890509194444019361515591407052578074988921) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanP3_exact : (q11EdgeS005G030082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P03AtanP3 = N3.frac (12194439079170232890509194444019361515591407052578074988921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9259181a18489895
  have hBridge2 : q11EdgeS005G030082P03AtanP2 = N3.frac (529795036986547971666768908904580081681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5ac23c7d6ce9c8a7
  have hBridge3 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge10 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (529795036986547971666768908904580081681 : Int) * (23017276923792440041 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (12194439079170232890509194444019361515591407052578074988921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P03AtanP2 * (q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (12194439079170232890509194444019361515591407052578074988921) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12194439079170232890509194444019361515591407052578074988921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (12194439079170232890509194444019361515591407052578074988921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P03AtanP2 * (q11EdgeS005G030082P03AtanDown ^ 2)) = q11EdgeS005G030082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03AtanDown ^ 2) 2 q11EdgeS005G030082P03AtanP2 q11EdgeS005G030082P03AtanP3 q11EdgeS005G030082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5b1499044be36340 : q11EdgeS005G030082P03AtanP4 = N3.frac (280682781215577733303122528593381319734112073292613849842247472870004631785761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanP4_exact : (q11EdgeS005G030082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P03AtanP4 = N3.frac (280682781215577733303122528593381319734112073292613849842247472870004631785761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5b1499044be36340
  have hBridge2 : q11EdgeS005G030082P03AtanP3 = N3.frac (12194439079170232890509194444019361515591407052578074988921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9259181a18489895
  have hBridge3 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge10 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12194439079170232890509194444019361515591407052578074988921 : Int) * (23017276923792440041 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (280682781215577733303122528593381319734112073292613849842247472870004631785761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P03AtanP3 * (q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (280682781215577733303122528593381319734112073292613849842247472870004631785761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280682781215577733303122528593381319734112073292613849842247472870004631785761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (280682781215577733303122528593381319734112073292613849842247472870004631785761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P03AtanP3 * (q11EdgeS005G030082P03AtanDown ^ 2)) = q11EdgeS005G030082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03AtanDown ^ 2) 3 q11EdgeS005G030082P03AtanP3 q11EdgeS005G030082P03AtanP4 q11EdgeS005G030082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6b5a1c44540fa108 : q11EdgeS005G030082P03AtanP5 = N3.frac (6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanP5_exact : (q11EdgeS005G030082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P03AtanP5 = N3.frac (6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6b5a1c44540fa108
  have hBridge2 : q11EdgeS005G030082P03AtanP4 = N3.frac (280682781215577733303122528593381319734112073292613849842247472870004631785761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5b1499044be36340
  have hBridge3 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge10 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280682781215577733303122528593381319734112073292613849842247472870004631785761 : Int) * (23017276923792440041 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P03AtanP4 * (q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P03AtanP4 * (q11EdgeS005G030082P03AtanDown ^ 2)) = q11EdgeS005G030082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03AtanDown ^ 2) 4 q11EdgeS005G030082P03AtanP4 q11EdgeS005G030082P03AtanP5 q11EdgeS005G030082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fd2808af592e1f98 : q11EdgeS005G030082P03AtanP6 = N3.frac (148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanP6_exact : (q11EdgeS005G030082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P03AtanP6 = N3.frac (148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fd2808af592e1f98
  have hBridge2 : q11EdgeS005G030082P03AtanP5 = N3.frac (6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6b5a1c44540fa108
  have hBridge3 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4797632429 : Int) * (4797632429 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (23017276923792440041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P03AtanDown ^ 2) = (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanDown) := pow_two q11EdgeS005G030082P03AtanDown
  have hBridge10 : (q11EdgeS005G030082P03AtanDown ^ 2) = N3.frac (23017276923792440041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6460553302979199523525077190051256983241825085832499272782743871911984621038761803375901350056201 : Int) * (23017276923792440041 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P03AtanP5 * (q11EdgeS005G030082P03AtanDown ^ 2)) = N3.frac (148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P03AtanP5 * (q11EdgeS005G030082P03AtanDown ^ 2)) = q11EdgeS005G030082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P03AtanDown ^ 2) 5 q11EdgeS005G030082P03AtanP5 q11EdgeS005G030082P03AtanP6 q11EdgeS005G030082P03AtanP5_exact hBridge19
def q11EdgeS005G030082P03AtanSeries : QI := ⟨((9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771 : Rat) / (45045 * 2 ^ 481)), ((9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G030082P03AtanShifted : QI := ⟨((18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643 : Rat) / (4295825958251953125 * 2 ^ 481)), ((18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G030082P03AtanPositive : QI := ⟨((23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643 : Rat) / (4295825958251953125 * 2 ^ 481)), ((23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G030082P03AtanValue : QI := ⟨((-981206393175 : Rat) / 1099511627776), ((-981206393173 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00c6e063eae324d8 : q11EdgeS005G030082P03AtanSeries.lo = N3.frac (9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e4ba366732a4ebc : q11EdgeS005G030082P03AtanSeries.hi = N3.frac (9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanSeries_exact : atser q11EdgeS005G030082P03AtanRatio = q11EdgeS005G030082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P03AtanRatio q11EdgeS005G030082P03AtanDown q11EdgeS005G030082P03AtanUp q11EdgeS005G030082P03AtanH0 q11EdgeS005G030082P03AtanP6 q11EdgeS005G030082P03AtanSeries
    q11EdgeS005G030082P03AtanDown_exact q11EdgeS005G030082P03AtanUp_exact q11EdgeS005G030082P03AtanH0_exact q11EdgeS005G030082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P03AtanDown = N3.frac (4797632429) (137438953472) := by simp only [q11EdgeS005G030082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P03AtanUp = N3.frac (38381059433) (1099511627776) := by simp only [q11EdgeS005G030082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P03AtanH0 = N3.frac (8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a8d464cdefd3b4a1
  have hBridge7 : q11EdgeS005G030082P03AtanP6 = N3.frac (148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_fd2808af592e1f98
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (4797632429 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4797632429 : Int) * (8329622666074614775419256316010271899847002766738854479373315276908701033268899997971729058727887876522787495758317 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (39962467824093009980233976172753952363813420612159050824553328969738298949476682507427201557354560363081673047125801585661993 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanH0) = N3.frac (39962467824093009980233976172753952363813420612159050824553328969738298949476682507427201557354560363081673047125801585661993) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4797632429 : Int) * (148704344455594157466141877110929875180527041152436567938768466758435819242916824186825323505029573234600014272744241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (713428785293344880322494739142329999511018761944347210708497282442880195714999984268404726606145825154347453318780621444591389 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanP6) = N3.frac (713428785293344880322494739142329999511018761944347210708497282442880195714999984268404726606145825154347453318780621444591389) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (713428785293344880322494739142329999511018761944347210708497282442880195714999984268404726606145825154347453318780621444591389 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (713428785293344880322494739142329999511018761944347210708497282442880195714999984268404726606145825154347453318780621444591389 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanP6) / (13 : Rat)) = N3.frac (713428785293344880322494739142329999511018761944347210708497282442880195714999984268404726606145825154347453318780621444591389) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((39962467824093009980233976172753952363813420612159050824553328969738298949476682507427201557354560363081673047125801585661993 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (713428785293344880322494739142329999511018761944347210708497282442880195714999984268404726606145825154347453318780621444591389 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanH0) - ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanP6) / (13 : Rat))) = N3.frac (9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((39962467824093009980233976172753952363813420612159050824553328969738298949476682507427201557354560363081673047125801585661993 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (713428785293344880322494739142329999511018761944347210708497282442880195714999984268404726606145825154347453318780621444591389 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9813305768513180507568298413708337857795484887606190836477702406537651967514661949543221835067077558696541088718638491247255499349576022015242481541 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanH0) + ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanP6) / (13 : Rat))) = N3.frac (9813305768513180507568298413708337857795484887606190836477702406537651967514661949543221835067077558696541088718638491247255499349576022015242481541) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((38381059433 : Int) * 137438953472 - (4797632429 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P03AtanUp - q11EdgeS005G030082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9813305768513180507568298413708337857795484887606190836477702406537651967514661949543221835067077558696541088718638491247255499349576022015242481541 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanH0) + ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P03AtanUp - q11EdgeS005G030082P03AtanDown)) = N3.frac (9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082P03AtanSeries.lo = N3.frac (9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00c6e063eae324d8
  have hBridge52 : q11EdgeS005G030082P03AtanSeries.hi = N3.frac (9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5e4ba366732a4ebc
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanH0) - ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanP6) / (13 : Rat))) = q11EdgeS005G030082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanH0) + ((q11EdgeS005G030082P03AtanDown * q11EdgeS005G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P03AtanUp - q11EdgeS005G030082P03AtanDown)) = q11EdgeS005G030082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1034046ba579cfa0 : q11EdgeS005G030082P03AtanShifted.lo = N3.frac (18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6db2eba01738e6a : q11EdgeS005G030082P03AtanShifted.hi = N3.frac (18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanShifted_exact : atanS q11EdgeS005G030082P03AtanReduced = q11EdgeS005G030082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P03AtanReduced q11EdgeS005G030082P03AtanRatio q11EdgeS005G030082P03AtanIndex q11EdgeS005G030082P03AtanSeries q11EdgeS005G030082P03AtanShifted
    q11EdgeS005G030082P03AtanIndex_exact q11EdgeS005G030082P03AtanRatio_exact q11EdgeS005G030082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P03AtanSeries.lo = N3.frac (9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_00c6e063eae324d8
  have hBridge9 : q11EdgeS005G030082P03AtanSeries.hi = N3.frac (9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5e4ba366732a4ebc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9813305768513180502624236931625457837160596345349843939866342386263325797304775782214062078762127667716496333338047922927627647850426315404224155771 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G030082P03AtanSeries.lo) = N3.frac (18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (9813305768768965275817482885464543255657322108309001579385204297360931077062254892770315658943860964004365149739611520823460655482514038658687381381 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G030082P03AtanSeries.hi) = N3.frac (18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P03AtanShifted.lo = N3.frac (18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1034046ba579cfa0
  have hBridge21 : q11EdgeS005G030082P03AtanShifted.hi = N3.frac (18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a6db2eba01738e6a
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G030082P03AtanSeries.lo) = q11EdgeS005G030082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G030082P03AtanSeries.hi) = q11EdgeS005G030082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_be4fd250bb4d97f5 : q11EdgeS005G030082P03AtanPositive.lo = N3.frac (23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a25c9682213dd22 : q11EdgeS005G030082P03AtanPositive.hi = N3.frac (23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P03AtanPositive_exact : atanP q11EdgeS005G030082P03AtanMagnitude = q11EdgeS005G030082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P03AtanMagnitude q11EdgeS005G030082P03AtanReduced q11EdgeS005G030082P03AtanShifted q11EdgeS005G030082P03AtanPositive
    q11EdgeS005G030082P03AtanReduced_exact q11EdgeS005G030082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P03AtanMagnitude = N3.frac (1246203941890236875347) (1004451735193750000000) := by simp only [q11EdgeS005G030082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1004451735193750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1004451735193750000000 < (1246203941890236875347 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082P03AtanShifted.lo = N3.frac (18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1034046ba579cfa0
  have hBridge24 : q11EdgeS005G030082P03AtanShifted.hi = N3.frac (18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a6db2eba01738e6a
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (18195198150899828214013596554834127623371612723620034897859461054875216675682974207417607840464159705281799150681609228436904853640057859543543717717638128557442677 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P03AtanShifted.hi) = N3.frac (23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (18195198150875434677114555924423260584776232526343802751405245707797819087836372667705760218533846024537198168661559790954297792649074349916095241523356828811573643 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P03AtanShifted.lo) = N3.frac (23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082P03AtanPositive.lo = N3.frac (23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_be4fd250bb4d97f5
  have hBridge46 : q11EdgeS005G030082P03AtanPositive.hi = N3.frac (23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a25c9682213dd22
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P03AtanShifted.hi) = q11EdgeS005G030082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P03AtanShifted.lo) = q11EdgeS005G030082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082P03AtanValue_exact : atanI q11EdgeS005G030082P03AtanArgument = q11EdgeS005G030082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P03AtanArgument q11EdgeS005G030082P03AtanMagnitude q11EdgeS005G030082P03AtanPositive q11EdgeS005G030082P03AtanValue
    q11EdgeS005G030082P03AtanMagnitude_exact q11EdgeS005G030082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P03AtanArgument = N3.frac (-1246203941890236875347) (1004451735193750000000) := by simp only [q11EdgeS005G030082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1004451735193750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1246203941890236875347 : Int) * 1 < (0 : Int) * 1004451735193750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P03AtanPositive.lo = N3.frac (23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_be4fd250bb4d97f5
  have hBridge10 : q11EdgeS005G030082P03AtanPositive.hi = N3.frac (23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4a25c9682213dd22
  have hBridge11 : (-q11EdgeS005G030082P03AtanPositive.hi) = N3.frac (-23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-981206393175 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14580950644612190087104235314321470704347365406275746596161872184123281695478175703439528359812056278392030509410959381848697101439256784953836953241688813472841728 rfl
  have hInt14 : (-23935093868517541922162858806020699325771486372105301556602820814717439898451579693832705995161749107600762143026412326969884702691490627873393211529351322539476597 : Int) * 1099511627776 < ((-981206393175 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12240026270553495578519247812515911849219682349221923671029199373174400108251137643102675240593635982520751036678930397876464272552431144508947046758311186527158271 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P03AtanPositive.hi)) = N3.frac (-981206393175) 1099511627776 := root129_rdn_cert (-981206393175 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P03AtanPositive.lo) = N3.frac (-23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-981206393173 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14580951339974467269976088007739315385165530326309460214890880140253273085880693997019720437901478790772267396677197607037069455707001566545477989346309043788972031 rfl
  have hInt19 : (-23935093868493148385129713291034003858847988759194882497380770228862553959269022796334369964212788860123450143004334428182713733970057669347318928465111583146293643 : Int) * 1099511627776 ≤ (-981206393173 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12240025575191218395647395119098067168401517429188210052300191417044408717848619349522483162504213470140514149412692172688091918284686362917306010653690956211027968 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P03AtanPositive.lo)) = N3.frac (-981206393173) 1099511627776 := root129_rup_cert (-981206393173 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P03AtanValue.lo = N3.frac (-981206393175) (1099511627776) := by simp only [q11EdgeS005G030082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P03AtanValue.hi = N3.frac (-981206393173) (1099511627776) := by simp only [q11EdgeS005G030082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-981206393175 : Int) * 1099511627776 = (-981206393175 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P03AtanPositive.hi)) = q11EdgeS005G030082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-981206393173 : Int) * 1099511627776 = (-981206393173 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P03AtanPositive.lo)) = q11EdgeS005G030082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P03 : EV := ⟨⟨((336204255875 : Rat) / 1099511627776), ((168102128383 : Rat) / 549755813888)⟩, ⟨((-435461875791 : Rat) / 2199023255552), ((-217730936503 : Rat) / 1099511627776)⟩, ⟨((-981206393175 : Rat) / 1099511627776), ((-981206393173 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082P03AtU_exact : edge q11EdgeS005G030082P03U q11EdgeS005G030082Y = q11EdgeS005G030082P03 := by
  refine q11Edge082_exact q11EdgeS005G030082P03U q11EdgeS005G030082Y q11EdgeS005G030082P03LogArgument q11EdgeS005G030082P03AtanArgument q11EdgeS005G030082P03LogValue q11EdgeS005G030082P03AtanValue q11EdgeS005G030082P03
    q11EdgeS005G030082P03LogArgument_exact q11EdgeS005G030082P03AtanArgument_exact q11EdgeS005G030082P03LogValue_exact q11EdgeS005G030082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P03U = N3.frac (-3738611825670710626041) (5853391802980792861250) := by simp only [q11EdgeS005G030082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (5853391802980792861250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3738611825670710626041 : Int) * 1 < (0 : Int) * 5853391802980792861250 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P03LogValue.lo = N3.frac (-435461875791) (1099511627776) := by simp only [q11EdgeS005G030082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P03LogValue.hi = N3.frac (-217730936503) (549755813888) := by simp only [q11EdgeS005G030082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-435461875791 : Int) * (2199023255552 : Int) = (-435461875791 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.lo) = N3.frac (-435461875791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-217730936503 : Int) * (1099511627776 : Int) = (-217730936503 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.hi) = N3.frac (-217730936503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P03AtanValue.lo = N3.frac (-981206393175) (1099511627776) := by simp only [q11EdgeS005G030082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P03AtanValue.hi = N3.frac (-981206393173) (1099511627776) := by simp only [q11EdgeS005G030082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-217730936503 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1317242564279 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1317242564279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5853391802980792861250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3738611825670710626041 : Int) * (-1317242564279 : Int) * (6435872349306107047736068014080000 : Int) = (4924658628090280584110420273789439 : Int) * 5853391802980792861250 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.hi) - (1 : Rat))) = N3.frac (4924658628090280584110420273789439) (6435872349306107047736068014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-981206393175 : Int) * (80448404366326338096700850176 : Int) = (-36959042407793611773849609375 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P03AtanValue.lo) = N3.frac (-36959042407793611773849609375) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4924658628090280584110420273789439 : Int) * 80448404366326338096700850176 + (-36959042407793611773849609375 : Int) * 6435872349306107047736068014080000) * (6435872349306107047736068014080000 : Int) = (1967935235466791642202451523789439 : Int) * 6435872349306107047736068014080000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P03AtanValue.lo)) = N3.frac (1967935235466791642202451523789439) (6435872349306107047736068014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-435461875791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2634485131343 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2634485131343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5853391802980792861250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3738611825670710626041 : Int) * (-2634485131343 : Int) * (12871744698612214095472136028160000 : Int) = (9849317266592595102713769641103063 : Int) * 5853391802980792861250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.lo) - (1 : Rat))) = N3.frac (9849317266592595102713769641103063) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-981206393173 : Int) * (80448404366326338096700850176 : Int) = (-36959042407718277893710078125 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P03AtanValue.hi) = N3.frac (-36959042407718277893710078125) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9849317266592595102713769641103063 : Int) * 80448404366326338096700850176 + (-36959042407718277893710078125 : Int) * 12871744698612214095472136028160000) * (12871744698612214095472136028160000 : Int) = (3935870481357670639720157141103063 : Int) * 12871744698612214095472136028160000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P03AtanValue.hi)) = N3.frac (3935870481357670639720157141103063) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6435872349306107047736068014080000 : Nat) := by decide +kernel
  have hInt79 : (336204255875 : Int) * 6435872349306107047736068014080000 ≤ (1967935235466791642202451523789439 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1967935235466791642202451523789439 : Int) * 1099511627776 < ((336204255875 : Int)+1) * 6435872349306107047736068014080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P03AtanValue.lo))) = N3.frac (336204255875) 1099511627776 := root129_rdn_cert (336204255875 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12871744698612214095472136028160000 : Nat) := by decide +kernel
  have hInt83 : ((336204256766 : Int)-1) * 12871744698612214095472136028160000 < (3935870481357670639720157141103063 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3935870481357670639720157141103063 : Int) * 1099511627776 ≤ (336204256766 : Int) * 12871744698612214095472136028160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P03AtanValue.hi))) = N3.frac (336204256766) 1099511627776 := root129_rup_cert (336204256766 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P03.g.lo = N3.frac (336204255875) (1099511627776) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (336204255875 : Int) * 1099511627776 = (336204255875 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P03AtanValue.lo))) = q11EdgeS005G030082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P03.g.hi = N3.frac (168102128383) (549755813888) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (336204256766 : Int) * 549755813888 = (168102128383 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P03AtanValue.hi))) = q11EdgeS005G030082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P03.l.lo = N3.frac (-435461875791) (2199023255552) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-435461875791 : Int) * 2199023255552 = (-435461875791 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.lo) = q11EdgeS005G030082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P03.l.hi = N3.frac (-217730936503) (1099511627776) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-217730936503 : Int) * 1099511627776 = (-217730936503 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P03LogValue.hi) = q11EdgeS005G030082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P03.a.lo = N3.frac (-981206393175) (1099511627776) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-981206393175 : Int) * 1099511627776 = (-981206393175 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P03AtanValue.lo = q11EdgeS005G030082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P03.a.hi = N3.frac (-981206393173) (1099511627776) := by simp only [q11EdgeS005G030082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-981206393173 : Int) * 1099511627776 = (-981206393173 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P03AtanValue.hi = q11EdgeS005G030082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P03_exact : edge (q11EdgeS005G030082X - pinnedEdge 3) q11EdgeS005G030082Y = q11EdgeS005G030082P03 := by
  rw [q11EdgeS005G030082P03U_exact]
  exact q11EdgeS005G030082P03AtU_exact

end Li2Lean.P0.Q11Data
end
