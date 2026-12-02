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

def q11EdgeS005G030082P07U : Rat := ((-3332653863580553528333 : Rat) / 2926695901490396430625)
def q11EdgeS005G030082P07LogArgument : Rat := ((13376659173189295049879135090642895433758889 : Rat) / 8565548899800684247990925395419740437890625)
def q11EdgeS005G030082P07AtanArgument : Rat := ((-3332653863580553528333 : Rat) / 1506677602790625000000)
theorem q11EdgeS005G030082P07U_exact : q11EdgeS005G030082X - pinnedEdge 7 = q11EdgeS005G030082P07U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2926695901490396430625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (36 : Int) * 23413567211923171445000) * (2926695901490396430625 : Int) = (-3332653863580553528333 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 7) = N3.frac (-3332653863580553528333) (2926695901490396430625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P07U = N3.frac (-3332653863580553528333) (2926695901490396430625) := by simp only [q11EdgeS005G030082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2926695901490396430625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2926695901490396430625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3332653863580553528333 : Int) * 2926695901490396430625 = (-3332653863580553528333 : Int) * 2926695901490396430625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 7) = q11EdgeS005G030082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P07LogArgument_exact : q11EdgeS005G030082P07U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P07LogArgument := by
  have hBridge1 : q11EdgeS005G030082P07U = N3.frac (-3332653863580553528333) (2926695901490396430625) := by simp only [q11EdgeS005G030082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2926695901490396430625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2926695901490396430625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8565548899800684247990925395419740437890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3332653863580553528333 : Int) * (-3332653863580553528333 : Int) * (8565548899800684247990925395419740437890625 : Int) = (11106581774438390687091547200017895433758889 : Int) * 2926695901490396430625 * 2926695901490396430625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P07U * q11EdgeS005G030082P07U) = N3.frac (11106581774438390687091547200017895433758889) (8565548899800684247990925395419740437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07U ^ 2) = (q11EdgeS005G030082P07U * q11EdgeS005G030082P07U) := pow_two q11EdgeS005G030082P07U
  have hBridge8 : (q11EdgeS005G030082P07U ^ 2) = N3.frac (11106581774438390687091547200017895433758889) (8565548899800684247990925395419740437890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2410684164465000000 : Int) * (2410684164465000000 : Int) * (21927805183489751674856769012274535521 : Int) = (5811398140802315168736225000000000000 : Int) * 4682713442384634289 * 4682713442384634289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G030082Y * q11EdgeS005G030082Y) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G030082Y ^ 2) = (q11EdgeS005G030082Y * q11EdgeS005G030082Y) := pow_two q11EdgeS005G030082Y
  have hBridge16 : (q11EdgeS005G030082Y ^ 2) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := hBridge15.trans hBridge14
  have hInt17 : (8565548899800684247990925395419740437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8565548899800684247990925395419740437890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((11106581774438390687091547200017895433758889 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 8565548899800684247990925395419740437890625) * (8565548899800684247990925395419740437890625 : Int) = (13376659173189295049879135090642895433758889 : Int) * 8565548899800684247990925395419740437890625 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P07U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (13376659173189295049879135090642895433758889) (8565548899800684247990925395419740437890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P07LogArgument = N3.frac (13376659173189295049879135090642895433758889) (8565548899800684247990925395419740437890625) := by simp only [q11EdgeS005G030082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (8565548899800684247990925395419740437890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8565548899800684247990925395419740437890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13376659173189295049879135090642895433758889 : Int) * 8565548899800684247990925395419740437890625 = (13376659173189295049879135090642895433758889 : Int) * 8565548899800684247990925395419740437890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P07U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P07AtanArgument_exact : q11EdgeS005G030082P07U / q11EdgeS005G030082Y = q11EdgeS005G030082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P07U = N3.frac (-3332653863580553528333) (2926695901490396430625) := by simp only [q11EdgeS005G030082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2926695901490396430625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1506677602790625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3332653863580553528333 : Int) * 4682713442384634289 * (1506677602790625000000 : Int) = (-3332653863580553528333 : Int) * 2926695901490396430625 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P07U / q11EdgeS005G030082Y) = N3.frac (-3332653863580553528333) (1506677602790625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P07AtanArgument = N3.frac (-3332653863580553528333) (1506677602790625000000) := by simp only [q11EdgeS005G030082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1506677602790625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1506677602790625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3332653863580553528333 : Int) * 1506677602790625000000 = (-3332653863580553528333 : Int) * 1506677602790625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P07U / q11EdgeS005G030082Y) = q11EdgeS005G030082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P07LogK : Int := 1
def q11EdgeS005G030082P07LogDown : Rat := ((858543478869 : Rat) / 1099511627776)
def q11EdgeS005G030082P07LogUp : Rat := ((429271739435 : Rat) / 549755813888)
def q11EdgeS005G030082P07LogY : Rat := ((-240968148907 : Rat) / 1958055106645)
theorem q11EdgeS005G030082P07LogK_exact : logRed q11EdgeS005G030082P07LogArgument = q11EdgeS005G030082P07LogK := by
  have hBridge1 : q11EdgeS005G030082P07LogArgument = N3.frac (13376659173189295049879135090642895433758889) (8565548899800684247990925395419740437890625) := by simp only [q11EdgeS005G030082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8565548899800684247990925395419740437890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-3587793301526611255616762868393261929782491 : Int) * 13376659173189295049879135090642895433758889 + (5602990390900671305639444965248261139634068 : Int) * 8565548899800684247990925395419740437890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P07LogArgument.num = (13376659173189295049879135090642895433758889 : Int) ∧ q11EdgeS005G030082P07LogArgument.den = (8565548899800684247990925395419740437890625 : Nat) := N3.canonical hInt2 (-3587793301526611255616762868393261929782491) (5602990390900671305639444965248261139634068) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13376659173189295049879135090642895433758889 := by decide +kernel
  have hInt6 : (13376659173189295049879135090642895433758889 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 13376659173189295049879135090642895433758889 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8565548899800684247990925395419740437890625 := by decide +kernel
  have hInt9 : (8565548899800684247990925395419740437890625 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 8565548899800684247990925395419740437890625 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (8565548899800684247990925395419740437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17131097799601368495981850790839480875781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13376659173189295049879135090642895433758889 : Int) * 1 * (17131097799601368495981850790839480875781250 : Int) = (13376659173189295049879135090642895433758889 : Int) * 8565548899800684247990925395419740437890625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P07LogArgument / pow2z (1 : Int)) = N3.frac (13376659173189295049879135090642895433758889) (17131097799601368495981850790839480875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (17131097799601368495981850790839480875781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (13376659173189295049879135090642895433758889 : Int) * 3 ≤ (4 : Int) * 17131097799601368495981850790839480875781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (17131097799601368495981850790839480875781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 17131097799601368495981850790839480875781250 ≤ (13376659173189295049879135090642895433758889 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13376659173189295049879135090642895433758889 : Int) - (Nat.log2 8565548899800684247990925395419740437890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G030082P07LogDown_exact : rdn (q11EdgeS005G030082P07LogArgument / pow2z q11EdgeS005G030082P07LogK) = q11EdgeS005G030082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogArgument = N3.frac (13376659173189295049879135090642895433758889) (8565548899800684247990925395419740437890625) := by simp only [q11EdgeS005G030082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8565548899800684247990925395419740437890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17131097799601368495981850790839480875781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13376659173189295049879135090642895433758889 : Int) * 1 * (17131097799601368495981850790839480875781250 : Int) = (13376659173189295049879135090642895433758889 : Int) * 8565548899800684247990925395419740437890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P07LogArgument / pow2z q11EdgeS005G030082P07LogK) = N3.frac (13376659173189295049879135090642895433758889) (17131097799601368495981850790839480875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17131097799601368495981850790839480875781250 : Nat) := by decide +kernel
  have hInt17 : (858543478869 : Int) * 17131097799601368495981850790839480875781250 ≤ (13376659173189295049879135090642895433758889 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13376659173189295049879135090642895433758889 : Int) * 1099511627776 < ((858543478869 : Int)+1) * 17131097799601368495981850790839480875781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082P07LogArgument / pow2z q11EdgeS005G030082P07LogK)) = N3.frac (858543478869) 1099511627776 := root129_rdn_cert (858543478869 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P07LogDown = N3.frac (858543478869) (1099511627776) := by simp only [q11EdgeS005G030082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (858543478869 : Int) * 1099511627776 = (858543478869 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082P07LogArgument / pow2z q11EdgeS005G030082P07LogK)) = q11EdgeS005G030082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P07LogUp_exact : rup (q11EdgeS005G030082P07LogArgument / pow2z q11EdgeS005G030082P07LogK) = q11EdgeS005G030082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogArgument = N3.frac (13376659173189295049879135090642895433758889) (8565548899800684247990925395419740437890625) := by simp only [q11EdgeS005G030082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8565548899800684247990925395419740437890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17131097799601368495981850790839480875781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13376659173189295049879135090642895433758889 : Int) * 1 * (17131097799601368495981850790839480875781250 : Int) = (13376659173189295049879135090642895433758889 : Int) * 8565548899800684247990925395419740437890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P07LogArgument / pow2z q11EdgeS005G030082P07LogK) = N3.frac (13376659173189295049879135090642895433758889) (17131097799601368495981850790839480875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (17131097799601368495981850790839480875781250 : Nat) := by decide +kernel
  have hInt17 : ((858543478870 : Int)-1) * 17131097799601368495981850790839480875781250 < (13376659173189295049879135090642895433758889 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (13376659173189295049879135090642895433758889 : Int) * 1099511627776 ≤ (858543478870 : Int) * 17131097799601368495981850790839480875781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082P07LogArgument / pow2z q11EdgeS005G030082P07LogK)) = N3.frac (858543478870) 1099511627776 := root129_rup_cert (858543478870 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P07LogUp = N3.frac (429271739435) (549755813888) := by simp only [q11EdgeS005G030082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (858543478870 : Int) * 549755813888 = (429271739435 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082P07LogArgument / pow2z q11EdgeS005G030082P07LogK)) = q11EdgeS005G030082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P07LogY_exact : logCoordinate q11EdgeS005G030082P07LogDown = q11EdgeS005G030082P07LogY := by
  have hBridge1 : q11EdgeS005G030082P07LogDown = N3.frac (858543478869) (1099511627776) := by simp only [q11EdgeS005G030082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((858543478869 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-240968148907 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P07LogDown - (1 : Rat)) = N3.frac (-240968148907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((858543478869 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1958055106645 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P07LogDown + (1 : Rat)) = N3.frac (1958055106645) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-240968148907 : Int) * 1099511627776 * (1958055106645 : Int) = (-240968148907 : Int) * 1099511627776 * (1958055106645 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P07LogDown - (1 : Rat)) / (q11EdgeS005G030082P07LogDown + (1 : Rat))) = N3.frac (-240968148907) (1958055106645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P07LogDown = ((q11EdgeS005G030082P07LogDown - (1 : Rat)) / (q11EdgeS005G030082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P07LogDown = N3.frac (-240968148907) (1958055106645) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-240968148907 : Int) * 1958055106645 = (-240968148907 : Int) * 1958055106645 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P07LogDown = q11EdgeS005G030082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P07LogH0 : Rat := ((577017951980379244981050259322831856895419330296743382393165608337488064029003263510217580024619835930624473285307357146083612 : Rat) / 574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125)
def q11EdgeS005G030082P07LogH1 : Rat := ((50371244929248556109295545145894924136215852816991500641715590892184570935550503744672727633521967463 : Rat) / 149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125)
def q11EdgeS005G030082P07LogH2 : Rat := ((7896616069884332876980871529776451810027748530609741651420731647843380607712 : Rat) / 39055544412636270566321979668269271049424610558898009421817255319402438328125)
def q11EdgeS005G030082P07LogH3 : Rat := ((1472595056498215975071372471773503811246779967340863 : Rat) / 10186684970517503416914040231338967866428130203833125)
def q11EdgeS005G030082P07LogH4 : Rat := ((42696368646333180682368116 : Rat) / 379564000265197669992446475)
def q11EdgeS005G030082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P07LogP1 : Rat := ((58065648787666125294649 : Rat) / 3833979800658562323156025)
def q11EdgeS005G030082P07LogP2 : Rat := ((3371619569132592566183895171789697217068033201 : Rat) / 14699401111857869288476248530070660701916493800625)
def q11EdgeS005G030082P07LogP3 : Rat := ((195775277746875307261733892549264103036170658265503316114895039641449 : Rat) / 56357206944641083068285684946997505121824834861324688920371219797117515625)
def q11EdgeS005G030082P07LogP4 : Rat := ((11367818518957849142716678016308750400741874056622402026553089394908141089991231750438306401 : Rat) / 216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625)
def q11EdgeS005G030082P07LogP5 : Rat := ((660079757603733361038372820794951198120263290404074525234308783474222278053498646334333206066147146473262667748249 : Rat) / 828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625)
def q11EdgeS005G030082P07LogP6 : Rat := ((38327959376866169885074853225550243604703612949831414655287015101315279189581125451493823715243378448034472853597191223978137154478819601 : Rat) / 3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625)
theorem q11EdgeS005G030082P07LogH6_exact : hsum (q11EdgeS005G030082P07LogY ^ 2) 6 0 = q11EdgeS005G030082P07LogH6 := by
  have hBridge1 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge8 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P07LogH5_exact : hsum (q11EdgeS005G030082P07LogY ^ 2) 5 1 = q11EdgeS005G030082P07LogH5 := by
  have hBridge1 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge8 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58065648787666125294649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3833979800658562323156025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH6)) = q11EdgeS005G030082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 5 0 q11EdgeS005G030082P07LogH6 q11EdgeS005G030082P07LogH5 q11EdgeS005G030082P07LogH6_exact hBridge32
theorem q11EdgeS005G030082P07LogH4_exact : hsum (q11EdgeS005G030082P07LogY ^ 2) 4 2 = q11EdgeS005G030082P07LogH4 := by
  have hBridge1 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge8 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogH4 = N3.frac (42696368646333180682368116) (379564000265197669992446475) := by simp only [q11EdgeS005G030082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42173777807244185554716275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58065648787666125294649 : Int) * (1 : Int) * (42173777807244185554716275 : Int) = (58065648787666125294649 : Int) * 3833979800658562323156025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH5) = N3.frac (58065648787666125294649) (42173777807244185554716275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42173777807244185554716275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (379564000265197669992446475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42173777807244185554716275 + (58065648787666125294649 : Int) * 9) * (379564000265197669992446475 : Int) = (42696368646333180682368116 : Int) * 9 * 42173777807244185554716275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH5)) = N3.frac (42696368646333180682368116) (379564000265197669992446475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (379564000265197669992446475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (379564000265197669992446475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42696368646333180682368116 : Int) * 379564000265197669992446475 = (42696368646333180682368116 : Int) * 379564000265197669992446475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH5)) = q11EdgeS005G030082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 4 1 q11EdgeS005G030082P07LogH5 q11EdgeS005G030082P07LogH4 q11EdgeS005G030082P07LogH5_exact hBridge32
theorem q11EdgeS005G030082P07LogH3_exact : hsum (q11EdgeS005G030082P07LogY ^ 2) 3 3 = q11EdgeS005G030082P07LogH3 := by
  have hBridge1 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge8 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogH3 = N3.frac (1472595056498215975071372471773503811246779967340863) (10186684970517503416914040231338967866428130203833125) := by simp only [q11EdgeS005G030082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P07LogH4 = N3.frac (42696368646333180682368116) (379564000265197669992446475) := by simp only [q11EdgeS005G030082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (379564000265197669992446475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1455240710073929059559148604476995409489732886261875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58065648787666125294649 : Int) * (42696368646333180682368116 : Int) * (1455240710073929059559148604476995409489732886261875 : Int) = (2479192346326702216031981042358343108149583011284 : Int) * 3833979800658562323156025 * 379564000265197669992446475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH4) = N3.frac (2479192346326702216031981042358343108149583011284) (1455240710073929059559148604476995409489732886261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1455240710073929059559148604476995409489732886261875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10186684970517503416914040231338967866428130203833125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1455240710073929059559148604476995409489732886261875 + (2479192346326702216031981042358343108149583011284 : Int) * 7) * (10186684970517503416914040231338967866428130203833125 : Int) = (1472595056498215975071372471773503811246779967340863 : Int) * 7 * 1455240710073929059559148604476995409489732886261875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH4)) = N3.frac (1472595056498215975071372471773503811246779967340863) (10186684970517503416914040231338967866428130203833125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10186684970517503416914040231338967866428130203833125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10186684970517503416914040231338967866428130203833125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1472595056498215975071372471773503811246779967340863 : Int) * 10186684970517503416914040231338967866428130203833125 = (1472595056498215975071372471773503811246779967340863 : Int) * 10186684970517503416914040231338967866428130203833125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH4)) = q11EdgeS005G030082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 3 2 q11EdgeS005G030082P07LogH4 q11EdgeS005G030082P07LogH3 q11EdgeS005G030082P07LogH4_exact hBridge32
theorem q11EdgeS005G030082P07LogH2_exact : hsum (q11EdgeS005G030082P07LogY ^ 2) 2 4 = q11EdgeS005G030082P07LogH2 := by
  have hBridge1 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge8 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogH2 = N3.frac (7896616069884332876980871529776451810027748530609741651420731647843380607712) (39055544412636270566321979668269271049424610558898009421817255319402438328125) := by simp only [q11EdgeS005G030082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P07LogH3 = N3.frac (1472595056498215975071372471773503811246779967340863) (10186684970517503416914040231338967866428130203833125) := by simp only [q11EdgeS005G030082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10186684970517503416914040231338967866428130203833125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39055544412636270566321979668269271049424610558898009421817255319402438328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58065648787666125294649 : Int) * (1472595056498215975071372471773503811246779967340863 : Int) * (39055544412636270566321979668269271049424610558898009421817255319402438328125 : Int) = (85507187357078763716475596122597600142826418830139767057280583962892942087 : Int) * 3833979800658562323156025 * 10186684970517503416914040231338967866428130203833125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH3) = N3.frac (85507187357078763716475596122597600142826418830139767057280583962892942087) (39055544412636270566321979668269271049424610558898009421817255319402438328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39055544412636270566321979668269271049424610558898009421817255319402438328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39055544412636270566321979668269271049424610558898009421817255319402438328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39055544412636270566321979668269271049424610558898009421817255319402438328125 + (85507187357078763716475596122597600142826418830139767057280583962892942087 : Int) * 5) * (39055544412636270566321979668269271049424610558898009421817255319402438328125 : Int) = (7896616069884332876980871529776451810027748530609741651420731647843380607712 : Int) * 5 * 39055544412636270566321979668269271049424610558898009421817255319402438328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH3)) = N3.frac (7896616069884332876980871529776451810027748530609741651420731647843380607712) (39055544412636270566321979668269271049424610558898009421817255319402438328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39055544412636270566321979668269271049424610558898009421817255319402438328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39055544412636270566321979668269271049424610558898009421817255319402438328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7896616069884332876980871529776451810027748530609741651420731647843380607712 : Int) * 39055544412636270566321979668269271049424610558898009421817255319402438328125 = (7896616069884332876980871529776451810027748530609741651420731647843380607712 : Int) * 39055544412636270566321979668269271049424610558898009421817255319402438328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH3)) = q11EdgeS005G030082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 2 3 q11EdgeS005G030082P07LogH3 q11EdgeS005G030082P07LogH2 q11EdgeS005G030082P07LogH3_exact hBridge32
theorem q11EdgeS005G030082P07LogH1_exact : hsum (q11EdgeS005G030082P07LogY ^ 2) 1 5 = q11EdgeS005G030082P07LogH1 := by
  have hBridge1 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge8 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogH1 = N3.frac (50371244929248556109295545145894924136215852816991500641715590892184570935550503744672727633521967463) (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125) := by simp only [q11EdgeS005G030082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P07LogH2 = N3.frac (7896616069884332876980871529776451810027748530609741651420731647843380607712) (39055544412636270566321979668269271049424610558898009421817255319402438328125) := by simp only [q11EdgeS005G030082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39055544412636270566321979668269271049424610558898009421817255319402438328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58065648787666125294649 : Int) * (7896616069884332876980871529776451810027748530609741651420731647843380607712 : Int) * (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 : Int) = (458522135324944056254850292778194544341410845241797061055020074387431907068558446858060408681733088 : Int) * 3833979800658562323156025 * 39055544412636270566321979668269271049424610558898009421817255319402438328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH2) = N3.frac (458522135324944056254850292778194544341410845241797061055020074387431907068558446858060408681733088) (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 + (458522135324944056254850292778194544341410845241797061055020074387431907068558446858060408681733088 : Int) * 3) * (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 : Int) = (50371244929248556109295545145894924136215852816991500641715590892184570935550503744672727633521967463 : Int) * 3 * 149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH2)) = N3.frac (50371244929248556109295545145894924136215852816991500641715590892184570935550503744672727633521967463) (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50371244929248556109295545145894924136215852816991500641715590892184570935550503744672727633521967463 : Int) * 149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 = (50371244929248556109295545145894924136215852816991500641715590892184570935550503744672727633521967463 : Int) * 149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH2)) = q11EdgeS005G030082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 1 4 q11EdgeS005G030082P07LogH2 q11EdgeS005G030082P07LogH1 q11EdgeS005G030082P07LogH2_exact hBridge32
theorem q11EdgeS005G030082P07LogH0_exact : hsum (q11EdgeS005G030082P07LogY ^ 2) 0 6 = q11EdgeS005G030082P07LogH0 := by
  have hBridge1 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge8 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P07LogH0 = N3.frac (577017951980379244981050259322831856895419330296743382393165608337488064029003263510217580024619835930624473285307357146083612) (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125) := by simp only [q11EdgeS005G030082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P07LogH1 = N3.frac (50371244929248556109295545145894924136215852816991500641715590892184570935550503744672727633521967463) (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125) := by simp only [q11EdgeS005G030082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (58065648787666125294649 : Int) * (50371244929248556109295545145894924136215852816991500641715590892184570935550503744672727633521967463 : Int) * (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 : Int) = (2924839017059254883239550952021699643757651394926143348995525901926456749687877151044830145921336709114753762446905066005487 : Int) * 3833979800658562323156025 * 149738168381770836159122084559350188775623325915249110741981712453391417085445835893444001674520703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH1) = N3.frac (2924839017059254883239550952021699643757651394926143348995525901926456749687877151044830145921336709114753762446905066005487) (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 + (2924839017059254883239550952021699643757651394926143348995525901926456749687877151044830145921336709114753762446905066005487 : Int) * 1) * (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 : Int) = (577017951980379244981050259322831856895419330296743382393165608337488064029003263510217580024619835930624473285307357146083612 : Int) * 1 * 574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH1)) = N3.frac (577017951980379244981050259322831856895419330296743382393165608337488064029003263510217580024619835930624473285307357146083612) (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (577017951980379244981050259322831856895419330296743382393165608337488064029003263510217580024619835930624473285307357146083612 : Int) * 574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 = (577017951980379244981050259322831856895419330296743382393165608337488064029003263510217580024619835930624473285307357146083612 : Int) * 574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P07LogY ^ 2) * q11EdgeS005G030082P07LogH1)) = q11EdgeS005G030082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 0 5 q11EdgeS005G030082P07LogH1 q11EdgeS005G030082P07LogH0 q11EdgeS005G030082P07LogH1_exact hBridge32
theorem q11EdgeS005G030082P07LogP0_exact : (q11EdgeS005G030082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P07LogP0 := by
  have hBridge1 : q11EdgeS005G030082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P07LogP1_exact : (q11EdgeS005G030082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P07LogP1 := by
  have hBridge1 : q11EdgeS005G030082P07LogP1 = N3.frac (58065648787666125294649) (3833979800658562323156025) := by simp only [q11EdgeS005G030082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge10 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (58065648787666125294649 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1 * 3833979800658562323156025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P07LogP0 * (q11EdgeS005G030082P07LogY ^ 2)) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58065648787666125294649 : Int) * 3833979800658562323156025 = (58065648787666125294649 : Int) * 3833979800658562323156025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P07LogP0 * (q11EdgeS005G030082P07LogY ^ 2)) = q11EdgeS005G030082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 0 q11EdgeS005G030082P07LogP0 q11EdgeS005G030082P07LogP1 q11EdgeS005G030082P07LogP0_exact hBridge19
theorem q11EdgeS005G030082P07LogP2_exact : (q11EdgeS005G030082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P07LogP2 := by
  have hBridge1 : q11EdgeS005G030082P07LogP2 = N3.frac (3371619569132592566183895171789697217068033201) (14699401111857869288476248530070660701916493800625) := by simp only [q11EdgeS005G030082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P07LogP1 = N3.frac (58065648787666125294649) (3833979800658562323156025) := by simp only [q11EdgeS005G030082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge10 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge9.trans hBridge8
  have hInt11 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14699401111857869288476248530070660701916493800625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (58065648787666125294649 : Int) * (58065648787666125294649 : Int) * (14699401111857869288476248530070660701916493800625 : Int) = (3371619569132592566183895171789697217068033201 : Int) * 3833979800658562323156025 * 3833979800658562323156025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P07LogP1 * (q11EdgeS005G030082P07LogY ^ 2)) = N3.frac (3371619569132592566183895171789697217068033201) (14699401111857869288476248530070660701916493800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14699401111857869288476248530070660701916493800625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14699401111857869288476248530070660701916493800625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3371619569132592566183895171789697217068033201 : Int) * 14699401111857869288476248530070660701916493800625 = (3371619569132592566183895171789697217068033201 : Int) * 14699401111857869288476248530070660701916493800625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P07LogP1 * (q11EdgeS005G030082P07LogY ^ 2)) = q11EdgeS005G030082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 1 q11EdgeS005G030082P07LogP1 q11EdgeS005G030082P07LogP2 q11EdgeS005G030082P07LogP1_exact hBridge19
theorem q11EdgeS005G030082P07LogP3_exact : (q11EdgeS005G030082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P07LogP3 := by
  have hBridge1 : q11EdgeS005G030082P07LogP3 = N3.frac (195775277746875307261733892549264103036170658265503316114895039641449) (56357206944641083068285684946997505121824834861324688920371219797117515625) := by simp only [q11EdgeS005G030082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P07LogP2 = N3.frac (3371619569132592566183895171789697217068033201) (14699401111857869288476248530070660701916493800625) := by simp only [q11EdgeS005G030082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge10 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge9.trans hBridge8
  have hInt11 : (14699401111857869288476248530070660701916493800625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (56357206944641083068285684946997505121824834861324688920371219797117515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3371619569132592566183895171789697217068033201 : Int) * (58065648787666125294649 : Int) * (56357206944641083068285684946997505121824834861324688920371219797117515625 : Int) = (195775277746875307261733892549264103036170658265503316114895039641449 : Int) * 14699401111857869288476248530070660701916493800625 * 3833979800658562323156025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P07LogP2 * (q11EdgeS005G030082P07LogY ^ 2)) = N3.frac (195775277746875307261733892549264103036170658265503316114895039641449) (56357206944641083068285684946997505121824834861324688920371219797117515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56357206944641083068285684946997505121824834861324688920371219797117515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (56357206944641083068285684946997505121824834861324688920371219797117515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (195775277746875307261733892549264103036170658265503316114895039641449 : Int) * 56357206944641083068285684946997505121824834861324688920371219797117515625 = (195775277746875307261733892549264103036170658265503316114895039641449 : Int) * 56357206944641083068285684946997505121824834861324688920371219797117515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P07LogP2 * (q11EdgeS005G030082P07LogY ^ 2)) = q11EdgeS005G030082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 2 q11EdgeS005G030082P07LogP2 q11EdgeS005G030082P07LogP3 q11EdgeS005G030082P07LogP2_exact hBridge19
theorem q11EdgeS005G030082P07LogP4_exact : (q11EdgeS005G030082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P07LogP4 := by
  have hBridge1 : q11EdgeS005G030082P07LogP4 = N3.frac (11367818518957849142716678016308750400741874056622402026553089394908141089991231750438306401) (216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625) := by simp only [q11EdgeS005G030082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P07LogP3 = N3.frac (195775277746875307261733892549264103036170658265503316114895039641449) (56357206944641083068285684946997505121824834861324688920371219797117515625) := by simp only [q11EdgeS005G030082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge10 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge9.trans hBridge8
  have hInt11 : (56357206944641083068285684946997505121824834861324688920371219797117515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (195775277746875307261733892549264103036170658265503316114895039641449 : Int) * (58065648787666125294649 : Int) * (216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625 : Int) = (11367818518957849142716678016308750400741874056622402026553089394908141089991231750438306401 : Int) * 56357206944641083068285684946997505121824834861324688920371219797117515625 * 3833979800658562323156025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P07LogP3 * (q11EdgeS005G030082P07LogY ^ 2)) = N3.frac (11367818518957849142716678016308750400741874056622402026553089394908141089991231750438306401) (216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11367818518957849142716678016308750400741874056622402026553089394908141089991231750438306401 : Int) * 216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625 = (11367818518957849142716678016308750400741874056622402026553089394908141089991231750438306401 : Int) * 216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P07LogP3 * (q11EdgeS005G030082P07LogY ^ 2)) = q11EdgeS005G030082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 3 q11EdgeS005G030082P07LogP3 q11EdgeS005G030082P07LogP4 q11EdgeS005G030082P07LogP3_exact hBridge19
theorem q11EdgeS005G030082P07LogP5_exact : (q11EdgeS005G030082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P07LogP5 := by
  have hBridge1 : q11EdgeS005G030082P07LogP5 = N3.frac (660079757603733361038372820794951198120263290404074525234308783474222278053498646334333206066147146473262667748249) (828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625) := by simp only [q11EdgeS005G030082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P07LogP4 = N3.frac (11367818518957849142716678016308750400741874056622402026553089394908141089991231750438306401) (216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625) := by simp only [q11EdgeS005G030082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge10 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge9.trans hBridge8
  have hInt11 : (216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11367818518957849142716678016308750400741874056622402026553089394908141089991231750438306401 : Int) * (58065648787666125294649 : Int) * (828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625 : Int) = (660079757603733361038372820794951198120263290404074525234308783474222278053498646334333206066147146473262667748249 : Int) * 216072393047288363865977033996176318579543038838743305543985155055398870253168594362834057250390625 * 3833979800658562323156025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P07LogP4 * (q11EdgeS005G030082P07LogY ^ 2)) = N3.frac (660079757603733361038372820794951198120263290404074525234308783474222278053498646334333206066147146473262667748249) (828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (660079757603733361038372820794951198120263290404074525234308783474222278053498646334333206066147146473262667748249 : Int) * 828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625 = (660079757603733361038372820794951198120263290404074525234308783474222278053498646334333206066147146473262667748249 : Int) * 828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P07LogP4 * (q11EdgeS005G030082P07LogY ^ 2)) = q11EdgeS005G030082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 4 q11EdgeS005G030082P07LogP4 q11EdgeS005G030082P07LogP5 q11EdgeS005G030082P07LogP4_exact hBridge19
theorem q11EdgeS005G030082P07LogP6_exact : (q11EdgeS005G030082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P07LogP6 := by
  have hBridge1 : q11EdgeS005G030082P07LogP6 = N3.frac (38327959376866169885074853225550243604703612949831414655287015101315279189581125451493823715243378448034472853597191223978137154478819601) (3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625) := by simp only [q11EdgeS005G030082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P07LogP5 = N3.frac (660079757603733361038372820794951198120263290404074525234308783474222278053498646334333206066147146473262667748249) (828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625) := by simp only [q11EdgeS005G030082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge10 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge9.trans hBridge8
  have hInt11 : (828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (660079757603733361038372820794951198120263290404074525234308783474222278053498646334333206066147146473262667748249 : Int) * (58065648787666125294649 : Int) * (3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625 : Int) = (38327959376866169885074853225550243604703612949831414655287015101315279189581125451493823715243378448034472853597191223978137154478819601 : Int) * 828417190423261168972309824488903545817693620348942624883362312316827716131768234284520562595524529901168426439914072265625 * 3833979800658562323156025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P07LogP5 * (q11EdgeS005G030082P07LogY ^ 2)) = N3.frac (38327959376866169885074853225550243604703612949831414655287015101315279189581125451493823715243378448034472853597191223978137154478819601) (3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38327959376866169885074853225550243604703612949831414655287015101315279189581125451493823715243378448034472853597191223978137154478819601 : Int) * 3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625 = (38327959376866169885074853225550243604703612949831414655287015101315279189581125451493823715243378448034472853597191223978137154478819601 : Int) * 3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P07LogP5 * (q11EdgeS005G030082P07LogY ^ 2)) = q11EdgeS005G030082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07LogY ^ 2) 5 q11EdgeS005G030082P07LogP5 q11EdgeS005G030082P07LogP6 q11EdgeS005G030082P07LogP5_exact hBridge19
def q11EdgeS005G030082P07LogPositive : QI := ⟨((490121732925 : Rat) / 1099511627776), ((245060866467 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082P07LogPositive_exact : logPos q11EdgeS005G030082P07LogArgument q11EdgeS005G030082P07LogK = q11EdgeS005G030082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P07LogArgument q11EdgeS005G030082P07LogK q11EdgeS005G030082P07LogDown q11EdgeS005G030082P07LogUp q11EdgeS005G030082P07LogY q11EdgeS005G030082P07LogH0 q11EdgeS005G030082P07LogP6 q11EdgeS005G030082P07LogPositive
    q11EdgeS005G030082P07LogDown_exact q11EdgeS005G030082P07LogUp_exact q11EdgeS005G030082P07LogY_exact q11EdgeS005G030082P07LogH0_exact q11EdgeS005G030082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P07LogDown = N3.frac (858543478869) (1099511627776) := by simp only [q11EdgeS005G030082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P07LogUp = N3.frac (429271739435) (549755813888) := by simp only [q11EdgeS005G030082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P07LogY = N3.frac (-240968148907) (1958055106645) := by simp only [q11EdgeS005G030082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P07LogH0 = N3.frac (577017951980379244981050259322831856895419330296743382393165608337488064029003263510217580024619835930624473285307357146083612) (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125) := by simp only [q11EdgeS005G030082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P07LogP6 = N3.frac (38327959376866169885074853225550243604703612949831414655287015101315279189581125451493823715243378448034472853597191223978137154478819601) (3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625) := by simp only [q11EdgeS005G030082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (858543478869 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1958055106645 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-240968148907 : Int) * 1 < (0 : Int) * 1958055106645 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G030082P07LogY) = N3.frac (240968148907) (1958055106645) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-240968148907) (1958055106645))
  have hInt18 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-240968148907 : Int) * (577017951980379244981050259322831856895419330296743382393165608337488064029003263510217580024619835930624473285307357146083612 : Int) * (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 : Int) = (-139042947774820201446925951281755111877298719909151875865683172328979064523276008768319069339341781350596627000112386732040106368288412084 : Int) * 1958055106645 * 574093112963319990097810708370810157251661678901817239044170082435561607279315386359172749878698499221509719522860452080078125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0) = N3.frac (-139042947774820201446925951281755111877298719909151875865683172328979064523276008768319069339341781350596627000112386732040106368288412084) (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-139042947774820201446925951281755111877298719909151875865683172328979064523276008768319069339341781350596627000112386732040106368288412084 : Int) * (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 : Int) = (-278085895549640402893851902563510223754597439818303751731366344657958129046552017536638138678683562701193254000224773464080212736576824168 : Int) * 1 * 1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) = N3.frac (-278085895549640402893851902563510223754597439818303751731366344657958129046552017536638138678683562701193254000224773464080212736576824168) (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6219046914800452093659479524784481405505600031612290981835198635796020377551809212380177934857456818822568037733867160791214158246373611792903373822130126953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (240968148907 : Int) * (38327959376866169885074853225550243604703612949831414655287015101315279189581125451493823715243378448034472853597191223978137154478819601 : Int) * (6219046914800452093659479524784481405505600031612290981835198635796020377551809212380177934857456818822568037733867160791214158246373611792903373822130126953125 : Int) = (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107 : Int) * 1958055106645 * 3176134774601101121431752647241890723393451070229233396017273834255857125226781726034274196553357861443993607962579620910500719461927466172119140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) = N3.frac (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107) (6219046914800452093659479524784481405505600031612290981835198635796020377551809212380177934857456818822568037733867160791214158246373611792903373822130126953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1958055106645 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-240968148907 : Int) * (-240968148907 : Int) * (3833979800658562323156025 : Int) = (58065648787666125294649 : Int) * 1958055106645 * 1958055106645 := by decide +kernel
  have hBridge37 : (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) = N3.frac (58065648787666125294649) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G030082P07LogY ^ 2) = (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogY) := pow_two q11EdgeS005G030082P07LogY
  have hBridge39 : (q11EdgeS005G030082P07LogY ^ 2) = N3.frac (58065648787666125294649) (3833979800658562323156025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3833979800658562323156025 - (58065648787666125294649 : Int) * 1) * (3833979800658562323156025 : Int) = (3775914151870896197861376 : Int) * 1 * 3833979800658562323156025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2)) = N3.frac (3775914151870896197861376) (3833979800658562323156025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6219046914800452093659479524784481405505600031612290981835198635796020377551809212380177934857456818822568037733867160791214158246373611792903373822130126953125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3833979800658562323156025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6124859409199407120648168333475107202865186894959726420578259436291042266335006561008539855047961451277759116155982272985971597700812145694746660044800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3775914151870896197861376 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107 : Int) * 3833979800658562323156025 * (6124859409199407120648168333475107202865186894959726420578259436291042266335006561008539855047961451277759116155982272985971597700812145694746660044800000000000 : Int) = (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107 : Int) * 6219046914800452093659479524784481405505600031612290981835198635796020377551809212380177934857456818822568037733867160791214158246373611792903373822130126953125 * (3775914151870896197861376 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))) = N3.frac (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107) (6124859409199407120648168333475107202865186894959726420578259436291042266335006561008539855047961451277759116155982272985971597700812145694746660044800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6124859409199407120648168333475107202865186894959726420578259436291042266335006561008539855047961451277759116155982272985971597700812145694746660044800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107 : Int) * (3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000 : Int) = (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107 : Int) * 1 * 6124859409199407120648168333475107202865186894959726420578259436291042266335006561008539855047961451277759116155982272985971597700812145694746660044800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2)))) = N3.frac (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107) (3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G030082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G030082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G030082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G030082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((429271739435 : Int) * 1099511627776 - (858543478869 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G030082P07LogUp - q11EdgeS005G030082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (858543478869 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (858543478869 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (858543478869 : Int) = (1 : Int) * 1099511627776 * (858543478869 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P07LogUp - q11EdgeS005G030082P07LogDown) / q11EdgeS005G030082P07LogDown) = N3.frac (1) (858543478869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (141484252352506304486972688503274976386185817273569680315357792978323076352338651559297270651607909524516235583203190505975943906888760565548647847034880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-278085895549640402893851902563510223754597439818303751731366344657958129046552017536638138678683562701193254000224773464080212736576824168 : Int) * 3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000 - (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107 : Int) * 1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625) * (141484252352506304486972688503274976386185817273569680315357792978323076352338651559297270651607909524516235583203190505975943906888760565548647847034880000000000 : Int) = (-35000948948479330410292564656354936019305341741182152158851194655398639583745597750465782553741417504672735050874730516886521008097506218475894226965603674350649 : Int) * 1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 * 3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) = N3.frac (-35000948948479330410292564656354936019305341741182152158851194655398639583745597750465782553741417504672735050874730516886521008097506218475894226965603674350649) (141484252352506304486972688503274976386185817273569680315357792978323076352338651559297270651607909524516235583203190505975943906888760565548647847034880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G030082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (141484252352506304486972688503274976386185817273569680315357792978323076352338651559297270651607909524516235583203190505975943906888760565548647847034880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-35000948948479330410292564656354936019305341741182152158851194655398639583745597750465782553741417504672735050874730516886521008097506218475894226965603674350649 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 141484252352506304486972688503274976386185817273569680315357792978323076352338651559297270651607909524516235583203190505975943906888760565548647847034880000000000) * (6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 : Int) = (3079514729652940621983933297759261334811553404706257139792312901310673605718357907459243424758624374318311455815820372568860039777876828111856399106223646892659558964427 : Int) * 141484252352506304486972688503274976386185817273569680315357792978323076352338651559297270651607909524516235583203190505975943906888760565548647847034880000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) + ((q11EdgeS005G030082P07LogK : Rat) * L2.lo)) = N3.frac (3079514729652940621983933297759261334811553404706257139792312901310673605718357907459243424758624374318311455815820372568860039777876828111856399106223646892659558964427) (6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-278085895549640402893851902563510223754597439818303751731366344657958129046552017536638138678683562701193254000224773464080212736576824168 : Int) * 3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000 + (9235817422426134155877476308895560357948344650895869847201663529757297887309262920752211318605574383611725416054857185456517342752921463591358326107 : Int) * 1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625) * (707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000 : Int) = (-175004744738129704402301949301759286041816959820538625565542081407586029367980117128392033299319565894167899889145035442215261020806620080027621418648810825091811 : Int) * 1124105951527553555184229090560029676662451628785557500480931908628882024281767497140099377037712900706974663338238561013110285126806640625 * 3062429704599703560324084166737553601432593447479863210289129718145521133167503280504269927523980725638879558077991136492985798850406072847373330022400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) = N3.frac (-175004744738129704402301949301759286041816959820538625565542081407586029367980117128392033299319565894167899889145035442215261020806620080027621418648810825091811) (707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (858543478869 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-175004744738129704402301949301759286041816959820538625565542081407586029367980117128392033299319565894167899889145035442215261020806620080027621418648810825091811 : Int) * 858543478869 + (1 : Int) * 707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000) * (707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000 : Int) = (-175004744737305726025930782792975534327866726257051959466032167523990405804176143411855291873946979166988473710214048526692983507283862225843366317311210825091811 : Int) * 707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000 * 858543478869 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) + ((q11EdgeS005G030082P07LogUp - q11EdgeS005G030082P07LogDown) / q11EdgeS005G030082P07LogDown)) = N3.frac (-175004744737305726025930782792975534327866726257051959466032167523990405804176143411855291873946979166988473710214048526692983507283862225843366317311210825091811) (707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G030082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-175004744737305726025930782792975534327866726257051959466032167523990405804176143411855291873946979166988473710214048526692983507283862225843366317311210825091811 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000) * (6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 : Int) = (3079514729702656696458928041417090214607401509114217844969605233726402517008676601847575810271532593206706845439039548402475300628655000173047654350864773352514805441333 : Int) * 707421261762531522434863442516374881930929086367848401576788964891615381761693257796486353258039547622581177916015952529879719534443802827743239235174400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) + ((q11EdgeS005G030082P07LogUp - q11EdgeS005G030082P07LogDown) / q11EdgeS005G030082P07LogDown)) + ((q11EdgeS005G030082P07LogK : Rat) * L2.hi)) = N3.frac (3079514729702656696458928041417090214607401509114217844969605233726402517008676601847575810271532593206706845439039548402475300628655000173047654350864773352514805441333) (6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (490121732925 : Int) * 6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 ≤ (3079514729652940621983933297759261334811553404706257139792312901310673605718357907459243424758624374318311455815820372568860039777876828111856399106223646892659558964427 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3079514729652940621983933297759261334811553404706257139792312901310673605718357907459243424758624374318311455815820372568860039777876828111856399106223646892659558964427 : Int) * 1099511627776 < ((490121732925 : Int)+1) * 6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) + ((q11EdgeS005G030082P07LogK : Rat) * L2.lo))) = N3.frac (490121732925) 1099511627776 := root129_rdn_cert (490121732925 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((490121732934 : Int)-1) * 6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 < (3079514729702656696458928041417090214607401509114217844969605233726402517008676601847575810271532593206706845439039548402475300628655000173047654350864773352514805441333 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3079514729702656696458928041417090214607401509114217844969605233726402517008676601847575810271532593206706845439039548402475300628655000173047654350864773352514805441333 : Int) * 1099511627776 ≤ (490121732934 : Int) * 6908410759399721898777963305823973456356729359061019546648329735269681462516535720668812043535542457251769315586093286424606636078552761989680070656000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) + ((q11EdgeS005G030082P07LogUp - q11EdgeS005G030082P07LogDown) / q11EdgeS005G030082P07LogDown)) + ((q11EdgeS005G030082P07LogK : Rat) * L2.hi))) = N3.frac (490121732934) 1099511627776 := root129_rup_cert (490121732934 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G030082P07LogPositive.lo = N3.frac (490121732925) (1099511627776) := by simp only [q11EdgeS005G030082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G030082P07LogPositive.hi = N3.frac (245060866467) (549755813888) := by simp only [q11EdgeS005G030082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (490121732925 : Int) * 1099511627776 = (490121732925 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) + ((q11EdgeS005G030082P07LogK : Rat) * L2.lo))) = q11EdgeS005G030082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (490121732934 : Int) * 549755813888 = (245060866467 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G030082P07LogY * q11EdgeS005G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G030082P07LogY) * q11EdgeS005G030082P07LogP6) / ((1 : Rat) - (q11EdgeS005G030082P07LogY ^ 2))))) + ((q11EdgeS005G030082P07LogUp - q11EdgeS005G030082P07LogDown) / q11EdgeS005G030082P07LogDown)) + ((q11EdgeS005G030082P07LogK : Rat) * L2.hi))) = q11EdgeS005G030082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G030082P07LogValue : QI := ⟨((490121732925 : Rat) / 1099511627776), ((245060866467 : Rat) / 549755813888)⟩
theorem q11EdgeS005G030082P07LogValue_exact : logI q11EdgeS005G030082P07LogArgument = q11EdgeS005G030082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P07LogArgument q11EdgeS005G030082P07LogK q11EdgeS005G030082P07LogPositive q11EdgeS005G030082P07LogValue q11EdgeS005G030082P07LogK_exact q11EdgeS005G030082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P07LogArgument = N3.frac (13376659173189295049879135090642895433758889) (8565548899800684247990925395419740437890625) := by simp only [q11EdgeS005G030082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8565548899800684247990925395419740437890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8565548899800684247990925395419740437890625 < (13376659173189295049879135090642895433758889 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P07LogPositive.lo = N3.frac (490121732925) (1099511627776) := by simp only [q11EdgeS005G030082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P07LogPositive.hi = N3.frac (245060866467) (549755813888) := by simp only [q11EdgeS005G030082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P07LogValue.lo = N3.frac (490121732925) (1099511627776) := by simp only [q11EdgeS005G030082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P07LogValue.hi = N3.frac (245060866467) (549755813888) := by simp only [q11EdgeS005G030082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (490121732925 : Int) * 1099511627776 = (490121732925 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P07LogPositive.lo = q11EdgeS005G030082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (245060866467 : Int) * 549755813888 = (245060866467 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P07LogPositive.hi = q11EdgeS005G030082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P07AtanMagnitude : Rat := ((3332653863580553528333 : Rat) / 1506677602790625000000)
def q11EdgeS005G030082P07AtanReduced : Rat := ((1506677602790625000000 : Rat) / 3332653863580553528333)
def q11EdgeS005G030082P07AtanRatio : Rat := ((-319298657999303528333 : Rat) / 8171985329951732056666)
def q11EdgeS005G030082P07AtanDown : Rat := ((-5370062675 : Rat) / 137438953472)
def q11EdgeS005G030082P07AtanUp : Rat := ((-42960501399 : Rat) / 1099511627776)
def q11EdgeS005G030082P07AtanIndex : Nat := 2
theorem q11EdgeS005G030082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P07AtanArgument = q11EdgeS005G030082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P07AtanArgument = N3.frac (-3332653863580553528333) (1506677602790625000000) := by simp only [q11EdgeS005G030082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1506677602790625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3332653863580553528333 : Int) * 1 < (0 : Int) * 1506677602790625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P07AtanArgument) = N3.frac (3332653863580553528333) (1506677602790625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3332653863580553528333) (1506677602790625000000))
  have hBridge8 : q11EdgeS005G030082P07AtanMagnitude = N3.frac (3332653863580553528333) (1506677602790625000000) := by simp only [q11EdgeS005G030082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1506677602790625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1506677602790625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3332653863580553528333 : Int) * 1506677602790625000000 = (3332653863580553528333 : Int) * 1506677602790625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P07AtanArgument) = q11EdgeS005G030082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P07AtanMagnitude = q11EdgeS005G030082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P07AtanMagnitude = N3.frac (3332653863580553528333) (1506677602790625000000) := by simp only [q11EdgeS005G030082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1506677602790625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1506677602790625000000 < (3332653863580553528333 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1506677602790625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1506677602790625000000 * (3332653863580553528333 : Int) = (1506677602790625000000 : Int) * 1 * (3332653863580553528333 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082P07AtanMagnitude) = N3.frac (1506677602790625000000) (3332653863580553528333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082P07AtanReduced = N3.frac (1506677602790625000000) (3332653863580553528333) := by simp only [q11EdgeS005G030082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1506677602790625000000 : Int) * 3332653863580553528333 = (1506677602790625000000 : Int) * 3332653863580553528333 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082P07AtanMagnitude) = q11EdgeS005G030082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082P07AtanIndex_exact : atIdx q11EdgeS005G030082P07AtanReduced = q11EdgeS005G030082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P07AtanReduced = N3.frac (1506677602790625000000) (3332653863580553528333) := by simp only [q11EdgeS005G030082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (3332653863580553528333 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 3332653863580553528333 ≤ (1506677602790625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (3332653863580553528333 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 3332653863580553528333 ≤ (1506677602790625000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3332653863580553528333 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1506677602790625000000 : Int) * 8 < (5 : Int) * 3332653863580553528333 := by decide +kernel
  have hBridge37 : q11EdgeS005G030082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G030082P07AtanIndex]
theorem q11EdgeS005G030082P07AtanRatio_exact : (q11EdgeS005G030082P07AtanReduced - (q11EdgeS005G030082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P07AtanReduced * ((q11EdgeS005G030082P07AtanIndex : Rat) / 4)) = q11EdgeS005G030082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P07AtanReduced = N3.frac (1506677602790625000000) (3332653863580553528333) := by simp only [q11EdgeS005G030082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G030082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G030082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6665307727161107056666 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1506677602790625000000 : Int) * 2 - (1 : Int) * 3332653863580553528333) * (6665307727161107056666 : Int) = (-319298657999303528333 : Int) * 3332653863580553528333 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P07AtanReduced - ((q11EdgeS005G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-319298657999303528333) (6665307727161107056666) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1506677602790625000000 : Int) * (1 : Int) * (3332653863580553528333 : Int) = (753338801395312500000 : Int) * 3332653863580553528333 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P07AtanReduced * ((q11EdgeS005G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (753338801395312500000) (3332653863580553528333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3332653863580553528333 + (753338801395312500000 : Int) * 1) * (3332653863580553528333 : Int) = (4085992664975866028333 : Int) * 1 * 3332653863580553528333 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P07AtanReduced * ((q11EdgeS005G030082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4085992664975866028333) (3332653863580553528333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6665307727161107056666 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3332653863580553528333 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8171985329951732056666 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4085992664975866028333 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-319298657999303528333 : Int) * 3332653863580553528333 * (8171985329951732056666 : Int) = (-319298657999303528333 : Int) * 6665307727161107056666 * (4085992664975866028333 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P07AtanReduced - ((q11EdgeS005G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P07AtanReduced * ((q11EdgeS005G030082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-319298657999303528333) (8171985329951732056666) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P07AtanRatio = N3.frac (-319298657999303528333) (8171985329951732056666) := by simp only [q11EdgeS005G030082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8171985329951732056666 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8171985329951732056666 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-319298657999303528333 : Int) * 8171985329951732056666 = (-319298657999303528333 : Int) * 8171985329951732056666 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P07AtanReduced - ((q11EdgeS005G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P07AtanReduced * ((q11EdgeS005G030082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P07AtanDown_exact : rdn q11EdgeS005G030082P07AtanRatio = q11EdgeS005G030082P07AtanDown := by
  have hBridge1 : q11EdgeS005G030082P07AtanRatio = N3.frac (-319298657999303528333) (8171985329951732056666) := by simp only [q11EdgeS005G030082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8171985329951732056666 : Nat) := by decide +kernel
  have hInt3 : (-42960501400 : Int) * 8171985329951732056666 ≤ (-319298657999303528333 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-319298657999303528333 : Int) * 1099511627776 < ((-42960501400 : Int)+1) * 8171985329951732056666 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P07AtanRatio) = N3.frac (-42960501400) 1099511627776 := root129_rdn_cert (-42960501400 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-42960501400 : Int) * 137438953472 = (-5370062675 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P07AtanRatio) = q11EdgeS005G030082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P07AtanUp_exact : rup q11EdgeS005G030082P07AtanRatio = q11EdgeS005G030082P07AtanUp := by
  have hBridge1 : q11EdgeS005G030082P07AtanRatio = N3.frac (-319298657999303528333) (8171985329951732056666) := by simp only [q11EdgeS005G030082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8171985329951732056666 : Nat) := by decide +kernel
  have hInt3 : ((-42960501399 : Int)-1) * 8171985329951732056666 < (-319298657999303528333 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-319298657999303528333 : Int) * 1099511627776 ≤ (-42960501399 : Int) * 8171985329951732056666 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P07AtanRatio) = N3.frac (-42960501399) 1099511627776 := root129_rup_cert (-42960501399 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P07AtanUp = N3.frac (-42960501399) (1099511627776) := by simp only [q11EdgeS005G030082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-42960501399 : Int) * 1099511627776 = (-42960501399 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P07AtanRatio) = q11EdgeS005G030082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P07AtanH0 : Rat := ((1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457 : Rat) / (693 * 2 ^ 370))
def q11EdgeS005G030082P07AtanH1 : Rat := ((29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991 : Rat) / (693 * 2 ^ 296))
def q11EdgeS005G030082P07AtanH2 : Rat := ((4665723453320237726301977217852575148081855076600161587101805748704797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G030082P07AtanH3 : Rat := ((35282488856272551468341907274285078035291318319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G030082P07AtanH4 : Rat := ((207524587088063536001999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G030082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P07AtanP1 : Rat := ((28837573133428155625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G030082P07AtanP2 : Rat := ((831605624225817373985668963489219140625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G030082P07AtanP3 : Rat := ((23981488006782181654807660407443356660942677630041259765625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G030082P07AtanP4 : Rat := ((691567914244011372457780697273554083361473815900421771528525211303863525390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G030082P07AtanP5 : Rat := ((19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G030082P07AtanP6 : Rat := ((575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G030082P07AtanH6_exact : hsum (-q11EdgeS005G030082P07AtanDown ^ 2) 6 0 = q11EdgeS005G030082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge8 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (-28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P07AtanH5_exact : hsum (-q11EdgeS005G030082P07AtanDown ^ 2) 5 1 = q11EdgeS005G030082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge8 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (-28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-28837573133428155625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH6)) = q11EdgeS005G030082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P07AtanDown ^ 2) 5 0 q11EdgeS005G030082P07AtanH6 q11EdgeS005G030082P07AtanH5 q11EdgeS005G030082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8c26642ca7d6c78c : q11EdgeS005G030082P07AtanH4 = N3.frac (207524587088063536001999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanH4_exact : hsum (-q11EdgeS005G030082P07AtanDown ^ 2) 4 2 = q11EdgeS005G030082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge8 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (-28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P07AtanH4 = N3.frac (207524587088063536001999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8c26642ca7d6c78c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28837573133428155625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-28837573133428155625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH5) = N3.frac (-28837573133428155625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-28837573133428155625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207524587088063536001999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH5)) = N3.frac (207524587088063536001999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207524587088063536001999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207524587088063536001999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH5)) = q11EdgeS005G030082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P07AtanDown ^ 2) 4 1 q11EdgeS005G030082P07AtanH5 q11EdgeS005G030082P07AtanH4 q11EdgeS005G030082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ada1c67489c6442 : q11EdgeS005G030082P07AtanH3 = N3.frac (35282488856272551468341907274285078035291318319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanH3_exact : hsum (-q11EdgeS005G030082P07AtanDown ^ 2) 3 3 = q11EdgeS005G030082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge8 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (-28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P07AtanH3 = N3.frac (35282488856272551468341907274285078035291318319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ada1c67489c6442
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P07AtanH4 = N3.frac (207524587088063536001999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8c26642ca7d6c78c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-28837573133428155625 : Int) * (207524587088063536001999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5984505457136512550095781369989512883094375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH4) = N3.frac (-5984505457136512550095781369989512883094375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5984505457136512550095781369989512883094375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35282488856272551468341907274285078035291318319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH4)) = N3.frac (35282488856272551468341907274285078035291318319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35282488856272551468341907274285078035291318319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35282488856272551468341907274285078035291318319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH4)) = q11EdgeS005G030082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P07AtanDown ^ 2) 3 2 q11EdgeS005G030082P07AtanH4 q11EdgeS005G030082P07AtanH3 q11EdgeS005G030082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50787e16efbf7706 : q11EdgeS005G030082P07AtanH2 = N3.frac (4665723453320237726301977217852575148081855076600161587101805748704797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanH2_exact : hsum (-q11EdgeS005G030082P07AtanDown ^ 2) 2 4 = q11EdgeS005G030082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge8 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (-28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P07AtanH2 = N3.frac (4665723453320237726301977217852575148081855076600161587101805748704797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_50787e16efbf7706
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P07AtanH3 = N3.frac (35282488856272551468341907274285078035291318319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ada1c67489c6442
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-28837573133428155625 : Int) * (35282488856272551468341907274285078035291318319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1017461352722123624816629194715173225156038920998519049878945394375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH3) = N3.frac (-1017461352722123624816629194715173225156038920998519049878945394375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1017461352722123624816629194715173225156038920998519049878945394375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4665723453320237726301977217852575148081855076600161587101805748704797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH3)) = N3.frac (4665723453320237726301977217852575148081855076600161587101805748704797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4665723453320237726301977217852575148081855076600161587101805748704797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4665723453320237726301977217852575148081855076600161587101805748704797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH3)) = q11EdgeS005G030082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P07AtanDown ^ 2) 2 3 q11EdgeS005G030082P07AtanH3 q11EdgeS005G030082P07AtanH2 q11EdgeS005G030082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2640b2a0f5789bb6 : q11EdgeS005G030082P07AtanH1 = N3.frac (29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanH1_exact : hsum (-q11EdgeS005G030082P07AtanDown ^ 2) 1 5 = q11EdgeS005G030082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge8 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (-28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P07AtanH1 = N3.frac (29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2640b2a0f5789bb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P07AtanH2 = N3.frac (4665723453320237726301977217852575148081855076600161587101805748704797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_50787e16efbf7706
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-28837573133428155625 : Int) * (4665723453320237726301977217852575148081855076600161587101805748704797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-26909628261094664568482478074235382207926846182430186195829367570812193818876859260006625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH2) = N3.frac (-26909628261094664568482478074235382207926846182430186195829367570812193818876859260006625) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-26909628261094664568482478074235382207926846182430186195829367570812193818876859260006625 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH2)) = N3.frac (29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH2)) = q11EdgeS005G030082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P07AtanDown ^ 2) 1 4 q11EdgeS005G030082P07AtanH2 q11EdgeS005G030082P07AtanH1 q11EdgeS005G030082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4aa1451230e5cbc : q11EdgeS005G030082P07AtanH0 = N3.frac (1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanH0_exact : hsum (-q11EdgeS005G030082P07AtanDown ^ 2) 0 6 = q11EdgeS005G030082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge8 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (-28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P07AtanH0 = N3.frac (1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d4aa1451230e5cbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P07AtanH1 = N3.frac (29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2640b2a0f5789bb6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-28837573133428155625 : Int) * (29382797280068048205932202148336161817972648087369524432363448369983067821514296836262792991 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-847328565428656233288835159114524811412755685086466449788464007744747702738622857463336661493167929600307224375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH1) = N3.frac (-847328565428656233288835159114524811412755685086466449788464007744747702738622857463336661493167929600307224375) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-847328565428656233288835159114524811412755685086466449788464007744747702738622857463336661493167929600307224375 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH1)) = N3.frac (1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P07AtanDown ^ 2)) * q11EdgeS005G030082P07AtanH1)) = q11EdgeS005G030082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P07AtanDown ^ 2) 0 5 q11EdgeS005G030082P07AtanH1 q11EdgeS005G030082P07AtanH0 q11EdgeS005G030082P07AtanH1_exact hBridge33
theorem q11EdgeS005G030082P07AtanP0_exact : (q11EdgeS005G030082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db4387763723eaf7 : q11EdgeS005G030082P07AtanP1 = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanP1_exact : (q11EdgeS005G030082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P07AtanP1 = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_db4387763723eaf7
  have hBridge2 : q11EdgeS005G030082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge10 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (28837573133428155625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P07AtanP0 * (q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28837573133428155625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (28837573133428155625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P07AtanP0 * (q11EdgeS005G030082P07AtanDown ^ 2)) = q11EdgeS005G030082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07AtanDown ^ 2) 0 q11EdgeS005G030082P07AtanP0 q11EdgeS005G030082P07AtanP1 q11EdgeS005G030082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_286abbd87d53a48c : q11EdgeS005G030082P07AtanP2 = N3.frac (831605624225817373985668963489219140625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanP2_exact : (q11EdgeS005G030082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P07AtanP2 = N3.frac (831605624225817373985668963489219140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_286abbd87d53a48c
  have hBridge2 : q11EdgeS005G030082P07AtanP1 = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_db4387763723eaf7
  have hBridge3 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge10 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28837573133428155625 : Int) * (28837573133428155625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (831605624225817373985668963489219140625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P07AtanP1 * (q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (831605624225817373985668963489219140625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (831605624225817373985668963489219140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (831605624225817373985668963489219140625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P07AtanP1 * (q11EdgeS005G030082P07AtanDown ^ 2)) = q11EdgeS005G030082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07AtanDown ^ 2) 1 q11EdgeS005G030082P07AtanP1 q11EdgeS005G030082P07AtanP2 q11EdgeS005G030082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d336201e39071ad3 : q11EdgeS005G030082P07AtanP3 = N3.frac (23981488006782181654807660407443356660942677630041259765625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanP3_exact : (q11EdgeS005G030082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P07AtanP3 = N3.frac (23981488006782181654807660407443356660942677630041259765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d336201e39071ad3
  have hBridge2 : q11EdgeS005G030082P07AtanP2 = N3.frac (831605624225817373985668963489219140625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_286abbd87d53a48c
  have hBridge3 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge10 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (831605624225817373985668963489219140625 : Int) * (28837573133428155625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (23981488006782181654807660407443356660942677630041259765625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P07AtanP2 * (q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (23981488006782181654807660407443356660942677630041259765625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23981488006782181654807660407443356660942677630041259765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (23981488006782181654807660407443356660942677630041259765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P07AtanP2 * (q11EdgeS005G030082P07AtanDown ^ 2)) = q11EdgeS005G030082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07AtanDown ^ 2) 2 q11EdgeS005G030082P07AtanP2 q11EdgeS005G030082P07AtanP3 q11EdgeS005G030082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d70f5e59a1f7506a : q11EdgeS005G030082P07AtanP4 = N3.frac (691567914244011372457780697273554083361473815900421771528525211303863525390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanP4_exact : (q11EdgeS005G030082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P07AtanP4 = N3.frac (691567914244011372457780697273554083361473815900421771528525211303863525390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d70f5e59a1f7506a
  have hBridge2 : q11EdgeS005G030082P07AtanP3 = N3.frac (23981488006782181654807660407443356660942677630041259765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d336201e39071ad3
  have hBridge3 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge10 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23981488006782181654807660407443356660942677630041259765625 : Int) * (28837573133428155625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (691567914244011372457780697273554083361473815900421771528525211303863525390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P07AtanP3 * (q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (691567914244011372457780697273554083361473815900421771528525211303863525390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691567914244011372457780697273554083361473815900421771528525211303863525390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (691567914244011372457780697273554083361473815900421771528525211303863525390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P07AtanP3 * (q11EdgeS005G030082P07AtanDown ^ 2)) = q11EdgeS005G030082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07AtanDown ^ 2) 3 q11EdgeS005G030082P07AtanP3 q11EdgeS005G030082P07AtanP4 q11EdgeS005G030082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf4cd7f737579430 : q11EdgeS005G030082P07AtanP5 = N3.frac (19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanP5_exact : (q11EdgeS005G030082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P07AtanP5 = N3.frac (19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cf4cd7f737579430
  have hBridge2 : q11EdgeS005G030082P07AtanP4 = N3.frac (691567914244011372457780697273554083361473815900421771528525211303863525390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d70f5e59a1f7506a
  have hBridge3 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge10 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (691567914244011372457780697273554083361473815900421771528525211303863525390625 : Int) * (28837573133428155625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P07AtanP4 * (q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P07AtanP4 * (q11EdgeS005G030082P07AtanDown ^ 2)) = q11EdgeS005G030082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07AtanDown ^ 2) 4 q11EdgeS005G030082P07AtanP4 q11EdgeS005G030082P07AtanP5 q11EdgeS005G030082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aba8acc24c7f97d5 : q11EdgeS005G030082P07AtanP6 = N3.frac (575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanP6_exact : (q11EdgeS005G030082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P07AtanP6 = N3.frac (575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_aba8acc24c7f97d5
  have hBridge2 : q11EdgeS005G030082P07AtanP5 = N3.frac (19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cf4cd7f737579430
  have hBridge3 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5370062675 : Int) * (-5370062675 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (28837573133428155625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P07AtanDown ^ 2) = (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanDown) := pow_two q11EdgeS005G030082P07AtanDown
  have hBridge10 : (q11EdgeS005G030082P07AtanDown ^ 2) = N3.frac (28837573133428155625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19943140303744049053088043904183618466321373985225925004567242997961845616077413582706451416015625 : Int) * (28837573133428155625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P07AtanP5 * (q11EdgeS005G030082P07AtanDown ^ 2)) = N3.frac (575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P07AtanP5 * (q11EdgeS005G030082P07AtanDown ^ 2)) = q11EdgeS005G030082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P07AtanDown ^ 2) 5 q11EdgeS005G030082P07AtanP5 q11EdgeS005G030082P07AtanP6 q11EdgeS005G030082P07AtanP5_exact hBridge19
def q11EdgeS005G030082P07AtanSeries : QI := ⟨((-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575 : Rat) / (9009 * 2 ^ 481)), ((-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS005G030082P07AtanShifted : QI := ⟨((11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901 : Rat) / (4295825958251953125 * 2 ^ 481)), ((2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS005G030082P07AtanPositive : QI := ⟨((6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377 : Rat) / (859165191650390625 * 2 ^ 481)), ((30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G030082P07AtanValue : QI := ⟨((-1260261548435 : Rat) / 1099511627776), ((-1260261548433 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2aa78700851713a5 : q11EdgeS005G030082P07AtanSeries.lo = N3.frac (-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_96b4aebe46e6fb31 : q11EdgeS005G030082P07AtanSeries.hi = N3.frac (-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanSeries_exact : atser q11EdgeS005G030082P07AtanRatio = q11EdgeS005G030082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P07AtanRatio q11EdgeS005G030082P07AtanDown q11EdgeS005G030082P07AtanUp q11EdgeS005G030082P07AtanH0 q11EdgeS005G030082P07AtanP6 q11EdgeS005G030082P07AtanSeries
    q11EdgeS005G030082P07AtanDown_exact q11EdgeS005G030082P07AtanUp_exact q11EdgeS005G030082P07AtanH0_exact q11EdgeS005G030082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P07AtanDown = N3.frac (-5370062675) (137438953472) := by simp only [q11EdgeS005G030082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P07AtanUp = N3.frac (-42960501399) (1099511627776) := by simp only [q11EdgeS005G030082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P07AtanH0 = N3.frac (1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d4aa1451230e5cbc
  have hBridge7 : q11EdgeS005G030082P07AtanP6 = N3.frac (575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_aba8acc24c7f97d5
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-5370062675 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G030082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-5370062675 : Int) * (1665753641533532164940379059701696288599247602861822380039967842702599807207391196094568310960287016340357773664457 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-8945201456144550839858273188855675873592847585211495545532296320297502350146607446271047056925630713736470376501598509842475 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanH0) = N3.frac (-8945201456144550839858273188855675873592847585211495545532296320297502350146607446271047056925630713736470376501598509842475) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G030082P07AtanDown) = N3.frac (5370062675) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5370062675) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5370062675 : Int) * (575111767019437615983178088737165511800935097059205643176284375656440508677607082516689971841149163305759429931640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (3088386234024377941082248082205290400219473594815142489570333170898329799007631402138521882330956150975738327205181121826171875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G030082P07AtanDown) * q11EdgeS005G030082P07AtanP6) = N3.frac (3088386234024377941082248082205290400219473594815142489570333170898329799007631402138521882330956150975738327205181121826171875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3088386234024377941082248082205290400219473594815142489570333170898329799007631402138521882330956150975738327205181121826171875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (3088386234024377941082248082205290400219473594815142489570333170898329799007631402138521882330956150975738327205181121826171875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G030082P07AtanDown) * q11EdgeS005G030082P07AtanP6) / (13 : Rat)) = N3.frac (3088386234024377941082248082205290400219473594815142489570333170898329799007631402138521882330956150975738327205181121826171875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-8945201456144550839858273188855675873592847585211495545532296320297502350146607446271047056925630713736470376501598509842475 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (3088386234024377941082248082205290400219473594815142489570333170898329799007631402138521882330956150975738327205181121826171875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanH0) - (((-q11EdgeS005G030082P07AtanDown) * q11EdgeS005G030082P07AtanP6) / (13 : Rat))) = N3.frac (-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-8945201456144550839858273188855675873592847585211495545532296320297502350146607446271047056925630713736470376501598509842475 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (3088386234024377941082248082205290400219473594815142489570333170898329799007631402138521882330956150975738327205181121826171875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-2196611016028716114038409715513086851844519525062523333724231138227888714233289812128713941514743446599667883206455543659956716397635707769434845825 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanH0) + (((-q11EdgeS005G030082P07AtanDown) * q11EdgeS005G030082P07AtanP6) / (13 : Rat))) = N3.frac (-2196611016028716114038409715513086851844519525062523333724231138227888714233289812128713941514743446599667883206455543659956716397635707769434845825) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-42960501399 : Int) * 137438953472 - (-5370062675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G030082P07AtanUp - q11EdgeS005G030082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2196611016028716114038409715513086851844519525062523333724231138227888714233289812128713941514743446599667883206455543659956716397635707769434845825 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanH0) + (((-q11EdgeS005G030082P07AtanDown) * q11EdgeS005G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P07AtanUp - q11EdgeS005G030082P07AtanDown)) = N3.frac (-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G030082P07AtanSeries.lo = N3.frac (-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2aa78700851713a5
  have hBridge53 : q11EdgeS005G030082P07AtanSeries.hi = N3.frac (-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_96b4aebe46e6fb31
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanH0) - (((-q11EdgeS005G030082P07AtanDown) * q11EdgeS005G030082P07AtanP6) / (13 : Rat))) = q11EdgeS005G030082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G030082P07AtanDown * q11EdgeS005G030082P07AtanH0) + (((-q11EdgeS005G030082P07AtanDown) * q11EdgeS005G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P07AtanUp - q11EdgeS005G030082P07AtanDown)) = q11EdgeS005G030082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a7f0ce3b52269c2d : q11EdgeS005G030082P07AtanShifted.lo = N3.frac (11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_854ecec89d750dd4 : q11EdgeS005G030082P07AtanShifted.hi = N3.frac (2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanShifted_exact : atanS q11EdgeS005G030082P07AtanReduced = q11EdgeS005G030082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P07AtanReduced q11EdgeS005G030082P07AtanRatio q11EdgeS005G030082P07AtanIndex q11EdgeS005G030082P07AtanSeries q11EdgeS005G030082P07AtanShifted
    q11EdgeS005G030082P07AtanIndex_exact q11EdgeS005G030082P07AtanRatio_exact q11EdgeS005G030082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P07AtanSeries.lo = N3.frac (-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2aa78700851713a5
  have hBridge9 : q11EdgeS005G030082P07AtanSeries.hi = N3.frac (-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_96b4aebe46e6fb31
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-2196611016028716118318913035870874678184515366999055828428421540641676204777771586993799042939320569963659212117160768912330037904016742620509064575 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G030082P07AtanSeries.lo) = N3.frac (11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (-2196611015977559160388572821161845772272152080921961185142730760063232892323771223483295176739386765538103071002260937744715685171048104440745865857 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G030082P07AtanSeries.hi) = N3.frac (2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P07AtanShifted.lo = N3.frac (11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a7f0ce3b52269c2d
  have hBridge21 : q11EdgeS005G030082P07AtanShifted.hi = N3.frac (2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_854ecec89d750dd4
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G030082P07AtanSeries.lo) = q11EdgeS005G030082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G030082P07AtanSeries.hi) = q11EdgeS005G030082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0b7501eb65c5beee : q11EdgeS005G030082P07AtanPositive.lo = N3.frac (6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03f7e0636ab62a6d : q11EdgeS005G030082P07AtanPositive.hi = N3.frac (30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P07AtanPositive_exact : atanP q11EdgeS005G030082P07AtanMagnitude = q11EdgeS005G030082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P07AtanMagnitude q11EdgeS005G030082P07AtanReduced q11EdgeS005G030082P07AtanShifted q11EdgeS005G030082P07AtanPositive
    q11EdgeS005G030082P07AtanReduced_exact q11EdgeS005G030082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P07AtanMagnitude = N3.frac (3332653863580553528333) (1506677602790625000000) := by simp only [q11EdgeS005G030082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1506677602790625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1506677602790625000000 < (3332653863580553528333 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082P07AtanShifted.lo = N3.frac (11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a7f0ce3b52269c2d
  have hBridge24 : q11EdgeS005G030082P07AtanShifted.hi = N3.frac (2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_854ecec89d750dd4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) - (2277611212649193661533672448092772532045986101093301008998374515073246743304367022383750880311438601309788876931200999184444833675003885928693050141717621602647887 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P07AtanShifted.hi) = N3.frac (6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (11388056063221574769199721016514133478016434819429676091352523104315503601274976203451922329208603900290130614132982425548702309025809576132087257914651656900182901 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P07AtanShifted.lo) = N3.frac (30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082P07AtanPositive.lo = N3.frac (6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0b7501eb65c5beee
  have hBridge46 : q11EdgeS005G030082P07AtanPositive.hi = N3.frac (30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03f7e0636ab62a6d
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P07AtanShifted.hi) = q11EdgeS005G030082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P07AtanShifted.lo) = q11EdgeS005G030082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082P07AtanValue_exact : atanI q11EdgeS005G030082P07AtanArgument = q11EdgeS005G030082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P07AtanArgument q11EdgeS005G030082P07AtanMagnitude q11EdgeS005G030082P07AtanPositive q11EdgeS005G030082P07AtanValue
    q11EdgeS005G030082P07AtanMagnitude_exact q11EdgeS005G030082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P07AtanArgument = N3.frac (-3332653863580553528333) (1506677602790625000000) := by simp only [q11EdgeS005G030082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1506677602790625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3332653863580553528333 : Int) * 1 < (0 : Int) * 1506677602790625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P07AtanPositive.lo = N3.frac (6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0b7501eb65c5beee
  have hBridge10 : q11EdgeS005G030082P07AtanPositive.hi = N3.frac (30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03f7e0636ab62a6d
  have hBridge11 : (-q11EdgeS005G030082P07AtanPositive.hi) = N3.frac (-30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1260261548435 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2202832488624123175228894731238739168960686541558680368207147303189185252574690609959878900391454666617329560247226072444296440449345201810726741278540841076391936 rfl
  have hInt14 : (-30742235956171401830077693713929826432531284079019428216655543418199755385012976158086543884486991231847829697554989692375480186314755401657401195138056494450867339 : Int) * 1099511627776 < ((-1260261548435 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24618144426541562490394588395598643384606361213938989898983924254108496551154622736582324700014237594295451985842663707280864933542342727652057258721459158923608063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P07AtanPositive.hi)) = N3.frac (-1260261548435) 1099511627776 := root129_rdn_cert (-1260261548435 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P07AtanPositive.lo) = N3.frac (-6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377) (((859165191650390625 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1260261548433 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (-6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 440566981956100783638162253815087003700095939789525445147757455300855528821768899301369628862404417827514801599511776442585703756314957428403155476632214278504447 rfl
  have hInt19 : (-6148447191229401658294989521080853764397934195469682470049671741674307383686032378366644680623951111771260981805987732139478883847019219849479479094832320738099377 : Int) * 1099511627776 ≤ (-1260261548433 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4923628401077036349486534371552389507013313611310008608290456856158680831924093770007071091218734034355041507618466179502446571042022628464153644523367785721495552 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P07AtanPositive.lo)) = N3.frac (-1260261548433) 1099511627776 := root129_rup_cert (-1260261548433 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P07AtanValue.lo = N3.frac (-1260261548435) (1099511627776) := by simp only [q11EdgeS005G030082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P07AtanValue.hi = N3.frac (-1260261548433) (1099511627776) := by simp only [q11EdgeS005G030082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1260261548435 : Int) * 1099511627776 = (-1260261548435 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P07AtanPositive.hi)) = q11EdgeS005G030082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1260261548433 : Int) * 1099511627776 = (-1260261548433 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P07AtanPositive.lo)) = q11EdgeS005G030082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P07 : EV := ⟨⟨((324181539239 : Rat) / 1099511627776), ((162090769623 : Rat) / 549755813888)⟩, ⟨((490121732925 : Rat) / 2199023255552), ((245060866467 : Rat) / 1099511627776)⟩, ⟨((-1260261548435 : Rat) / 1099511627776), ((-1260261548433 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082P07AtU_exact : edge q11EdgeS005G030082P07U q11EdgeS005G030082Y = q11EdgeS005G030082P07 := by
  refine q11Edge082_exact q11EdgeS005G030082P07U q11EdgeS005G030082Y q11EdgeS005G030082P07LogArgument q11EdgeS005G030082P07AtanArgument q11EdgeS005G030082P07LogValue q11EdgeS005G030082P07AtanValue q11EdgeS005G030082P07
    q11EdgeS005G030082P07LogArgument_exact q11EdgeS005G030082P07AtanArgument_exact q11EdgeS005G030082P07LogValue_exact q11EdgeS005G030082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P07U = N3.frac (-3332653863580553528333) (2926695901490396430625) := by simp only [q11EdgeS005G030082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2926695901490396430625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3332653863580553528333 : Int) * 1 < (0 : Int) * 2926695901490396430625 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P07LogValue.lo = N3.frac (490121732925) (1099511627776) := by simp only [q11EdgeS005G030082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P07LogValue.hi = N3.frac (245060866467) (549755813888) := by simp only [q11EdgeS005G030082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (490121732925 : Int) * (2199023255552 : Int) = (490121732925 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.lo) = N3.frac (490121732925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (245060866467 : Int) * (1099511627776 : Int) = (245060866467 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.hi) = N3.frac (245060866467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P07AtanValue.lo = N3.frac (-1260261548435) (1099511627776) := by simp only [q11EdgeS005G030082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P07AtanValue.hi = N3.frac (-1260261548433) (1099511627776) := by simp only [q11EdgeS005G030082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((245060866467 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-854450761309 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.hi) - (1 : Rat)) = N3.frac (-854450761309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2926695901490396430625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3332653863580553528333 : Int) * (-854450761309 : Int) * (3217936174653053523868034007040000 : Int) = (2847588630915784190931757951667897 : Int) * 2926695901490396430625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.hi) - (1 : Rat))) = N3.frac (2847588630915784190931757951667897) (3217936174653053523868034007040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-1260261548435 : Int) * (80448404366326338096700850176 : Int) = (-47470196217131173490035546875 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P07AtanValue.lo) = N3.frac (-47470196217131173490035546875) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3217936174653053523868034007040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2847588630915784190931757951667897 : Int) * 80448404366326338096700850176 + (-47470196217131173490035546875 : Int) * 3217936174653053523868034007040000) * (3217936174653053523868034007040000 : Int) = (948780782230537251330336076667897 : Int) * 3217936174653053523868034007040000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P07AtanValue.lo)) = N3.frac (948780782230537251330336076667897) (3217936174653053523868034007040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((490121732925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1708901522627 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1708901522627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2926695901490396430625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3332653863580553528333 : Int) * (-1708901522627 : Int) * (6435872349306107047736068014080000 : Int) = (5695177261861562266635740885090791 : Int) * 2926695901490396430625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.lo) - (1 : Rat))) = N3.frac (5695177261861562266635740885090791) (6435872349306107047736068014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-1260261548433 : Int) * (80448404366326338096700850176 : Int) = (-47470196217055839609896015625 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P07AtanValue.hi) = N3.frac (-47470196217055839609896015625) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6435872349306107047736068014080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5695177261861562266635740885090791 : Int) * 80448404366326338096700850176 + (-47470196217055839609896015625 : Int) * 6435872349306107047736068014080000) * (6435872349306107047736068014080000 : Int) = (1897561564497095097844059635090791 : Int) * 6435872349306107047736068014080000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P07AtanValue.hi)) = N3.frac (1897561564497095097844059635090791) (6435872349306107047736068014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3217936174653053523868034007040000 : Nat) := by decide +kernel
  have hInt79 : (324181539239 : Int) * 3217936174653053523868034007040000 ≤ (948780782230537251330336076667897 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (948780782230537251330336076667897 : Int) * 1099511627776 < ((324181539239 : Int)+1) * 3217936174653053523868034007040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P07AtanValue.lo))) = N3.frac (324181539239) 1099511627776 := root129_rdn_cert (324181539239 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6435872349306107047736068014080000 : Nat) := by decide +kernel
  have hInt83 : ((324181539246 : Int)-1) * 6435872349306107047736068014080000 < (1897561564497095097844059635090791 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1897561564497095097844059635090791 : Int) * 1099511627776 ≤ (324181539246 : Int) * 6435872349306107047736068014080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P07AtanValue.hi))) = N3.frac (324181539246) 1099511627776 := root129_rup_cert (324181539246 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P07.g.lo = N3.frac (324181539239) (1099511627776) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (324181539239 : Int) * 1099511627776 = (324181539239 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P07AtanValue.lo))) = q11EdgeS005G030082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P07.g.hi = N3.frac (162090769623) (549755813888) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (324181539246 : Int) * 549755813888 = (162090769623 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P07AtanValue.hi))) = q11EdgeS005G030082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P07.l.lo = N3.frac (490121732925) (2199023255552) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (490121732925 : Int) * 2199023255552 = (490121732925 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.lo) = q11EdgeS005G030082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P07.l.hi = N3.frac (245060866467) (1099511627776) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (245060866467 : Int) * 1099511627776 = (245060866467 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P07LogValue.hi) = q11EdgeS005G030082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P07.a.lo = N3.frac (-1260261548435) (1099511627776) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1260261548435 : Int) * 1099511627776 = (-1260261548435 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P07AtanValue.lo = q11EdgeS005G030082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P07.a.hi = N3.frac (-1260261548433) (1099511627776) := by simp only [q11EdgeS005G030082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1260261548433 : Int) * 1099511627776 = (-1260261548433 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P07AtanValue.hi = q11EdgeS005G030082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P07_exact : edge (q11EdgeS005G030082X - pinnedEdge 7) q11EdgeS005G030082Y = q11EdgeS005G030082P07 := by
  rw [q11EdgeS005G030082P07U_exact]
  exact q11EdgeS005G030082P07AtU_exact

end Li2Lean.P0.Q11Data
end
