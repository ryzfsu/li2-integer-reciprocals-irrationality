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

def q11EdgeS005G030082P05U : Rat := ((-10403919552831817682707 : Rat) / 11706783605961585722500)
def q11EdgeS005G030082P05LogArgument : Rat := ((144562780441810679014922706081792043326847849 : Rat) / 137048782396810947967854806326715847006250000)
def q11EdgeS005G030082P05AtanArgument : Rat := ((-10403919552831817682707 : Rat) / 6026710411162500000000)
theorem q11EdgeS005G030082P05U_exact : q11EdgeS005G030082X - pinnedEdge 5 = q11EdgeS005G030082P05U := by
  have hBridge1 : q11EdgeS005G030082X = N3.frac (-320967795230860351039) (23413567211923171445000) := by simp only [q11EdgeS005G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23413567211923171445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-320967795230860351039 : Int) * 32 - (28 : Int) * 23413567211923171445000) * (11706783605961585722500 : Int) = (-10403919552831817682707 : Int) * 23413567211923171445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082X - pinnedEdge 5) = N3.frac (-10403919552831817682707) (11706783605961585722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G030082P05U = N3.frac (-10403919552831817682707) (11706783605961585722500) := by simp only [q11EdgeS005G030082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10403919552831817682707 : Int) * 11706783605961585722500 = (-10403919552831817682707 : Int) * 11706783605961585722500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G030082X - pinnedEdge 5) = q11EdgeS005G030082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G030082P05LogArgument_exact : q11EdgeS005G030082P05U ^ 2 + q11EdgeS005G030082Y ^ 2 = q11EdgeS005G030082P05LogArgument := by
  have hBridge1 : q11EdgeS005G030082P05U = N3.frac (-10403919552831817682707) (11706783605961585722500) := by simp only [q11EdgeS005G030082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10403919552831817682707 : Int) * (-10403919552831817682707 : Int) * (137048782396810947967854806326715847006250000 : Int) = (108241542061796209210321299831792043326847849 : Int) * 11706783605961585722500 * 11706783605961585722500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P05U * q11EdgeS005G030082P05U) = N3.frac (108241542061796209210321299831792043326847849) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05U ^ 2) = (q11EdgeS005G030082P05U * q11EdgeS005G030082P05U) := pow_two q11EdgeS005G030082P05U
  have hBridge8 : (q11EdgeS005G030082P05U ^ 2) = N3.frac (108241542061796209210321299831792043326847849) (137048782396810947967854806326715847006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2410684164465000000 : Int) * (2410684164465000000 : Int) * (21927805183489751674856769012274535521 : Int) = (5811398140802315168736225000000000000 : Int) * 4682713442384634289 * 4682713442384634289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G030082Y * q11EdgeS005G030082Y) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G030082Y ^ 2) = (q11EdgeS005G030082Y * q11EdgeS005G030082Y) := pow_two q11EdgeS005G030082Y
  have hBridge16 : (q11EdgeS005G030082Y ^ 2) = N3.frac (5811398140802315168736225000000000000) (21927805183489751674856769012274535521) := hBridge15.trans hBridge14
  have hInt17 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21927805183489751674856769012274535521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((108241542061796209210321299831792043326847849 : Int) * 21927805183489751674856769012274535521 + (5811398140802315168736225000000000000 : Int) * 137048782396810947967854806326715847006250000) * (137048782396810947967854806326715847006250000 : Int) = (144562780441810679014922706081792043326847849 : Int) * 137048782396810947967854806326715847006250000 * 21927805183489751674856769012274535521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G030082P05U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G030082P05LogArgument = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (144562780441810679014922706081792043326847849 : Int) * 137048782396810947967854806326715847006250000 = (144562780441810679014922706081792043326847849 : Int) * 137048782396810947967854806326715847006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G030082P05U ^ 2) + (q11EdgeS005G030082Y ^ 2)) = q11EdgeS005G030082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G030082P05AtanArgument_exact : q11EdgeS005G030082P05U / q11EdgeS005G030082Y = q11EdgeS005G030082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G030082P05U = N3.frac (-10403919552831817682707) (11706783605961585722500) := by simp only [q11EdgeS005G030082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082Y = N3.frac (2410684164465000000) (4682713442384634289) := by simp only [q11EdgeS005G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2410684164465000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10403919552831817682707 : Int) * 4682713442384634289 * (6026710411162500000000 : Int) = (-10403919552831817682707 : Int) * 11706783605961585722500 * (2410684164465000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P05U / q11EdgeS005G030082Y) = N3.frac (-10403919552831817682707) (6026710411162500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G030082P05AtanArgument = N3.frac (-10403919552831817682707) (6026710411162500000000) := by simp only [q11EdgeS005G030082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-10403919552831817682707 : Int) * 6026710411162500000000 = (-10403919552831817682707 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P05U / q11EdgeS005G030082Y) = q11EdgeS005G030082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G030082P05LogK : Int := 0
def q11EdgeS005G030082P05LogDown : Rat := ((1159794747969 : Rat) / 1099511627776)
def q11EdgeS005G030082P05LogUp : Rat := ((579897373985 : Rat) / 549755813888)
def q11EdgeS005G030082P05LogY : Rat := ((60283120193 : Rat) / 2259306375745)
theorem q11EdgeS005G030082P05LogK_exact : logRed q11EdgeS005G030082P05LogArgument = q11EdgeS005G030082P05LogK := by
  have hBridge1 : q11EdgeS005G030082P05LogArgument = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137048782396810947967854806326715847006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (56265320540171508101270344214719379849404649 : Int) * 144562780441810679014922706081792043326847849 + (-59350189308403408351476021132505847650311913 : Int) * 137048782396810947967854806326715847006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G030082P05LogArgument.num = (144562780441810679014922706081792043326847849 : Int) ∧ q11EdgeS005G030082P05LogArgument.den = (137048782396810947967854806326715847006250000 : Nat) := N3.canonical hInt2 (56265320540171508101270344214719379849404649) (-59350189308403408351476021132505847650311913) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144562780441810679014922706081792043326847849 := by decide +kernel
  have hInt6 : (144562780441810679014922706081792043326847849 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 144562780441810679014922706081792043326847849 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 137048782396810947967854806326715847006250000 := by decide +kernel
  have hInt9 : (137048782396810947967854806326715847006250000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 137048782396810947967854806326715847006250000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (144562780441810679014922706081792043326847849 : Int) * 1 * (137048782396810947967854806326715847006250000 : Int) = (144562780441810679014922706081792043326847849 : Int) * 137048782396810947967854806326715847006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P05LogArgument / pow2z (0 : Int)) = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (137048782396810947967854806326715847006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (144562780441810679014922706081792043326847849 : Int) * 3 ≤ (4 : Int) * 137048782396810947967854806326715847006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G030082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (137048782396810947967854806326715847006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 137048782396810947967854806326715847006250000 ≤ (144562780441810679014922706081792043326847849 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G030082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G030082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G030082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144562780441810679014922706081792043326847849 : Int) - (Nat.log2 137048782396810947967854806326715847006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G030082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G030082P05LogDown_exact : rdn (q11EdgeS005G030082P05LogArgument / pow2z q11EdgeS005G030082P05LogK) = q11EdgeS005G030082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogArgument = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (144562780441810679014922706081792043326847849 : Int) * 1 * (137048782396810947967854806326715847006250000 : Int) = (144562780441810679014922706081792043326847849 : Int) * 137048782396810947967854806326715847006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P05LogArgument / pow2z q11EdgeS005G030082P05LogK) = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (137048782396810947967854806326715847006250000 : Nat) := by decide +kernel
  have hInt17 : (1159794747969 : Int) * 137048782396810947967854806326715847006250000 ≤ (144562780441810679014922706081792043326847849 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (144562780441810679014922706081792043326847849 : Int) * 1099511627776 < ((1159794747969 : Int)+1) * 137048782396810947967854806326715847006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G030082P05LogArgument / pow2z q11EdgeS005G030082P05LogK)) = N3.frac (1159794747969) 1099511627776 := root129_rdn_cert (1159794747969 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P05LogDown = N3.frac (1159794747969) (1099511627776) := by simp only [q11EdgeS005G030082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1159794747969 : Int) * 1099511627776 = (1159794747969 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G030082P05LogArgument / pow2z q11EdgeS005G030082P05LogK)) = q11EdgeS005G030082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P05LogUp_exact : rup (q11EdgeS005G030082P05LogArgument / pow2z q11EdgeS005G030082P05LogK) = q11EdgeS005G030082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G030082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G030082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G030082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogArgument = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (137048782396810947967854806326715847006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (144562780441810679014922706081792043326847849 : Int) * 1 * (137048782396810947967854806326715847006250000 : Int) = (144562780441810679014922706081792043326847849 : Int) * 137048782396810947967854806326715847006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P05LogArgument / pow2z q11EdgeS005G030082P05LogK) = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (137048782396810947967854806326715847006250000 : Nat) := by decide +kernel
  have hInt17 : ((1159794747970 : Int)-1) * 137048782396810947967854806326715847006250000 < (144562780441810679014922706081792043326847849 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (144562780441810679014922706081792043326847849 : Int) * 1099511627776 ≤ (1159794747970 : Int) * 137048782396810947967854806326715847006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G030082P05LogArgument / pow2z q11EdgeS005G030082P05LogK)) = N3.frac (1159794747970) 1099511627776 := root129_rup_cert (1159794747970 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G030082P05LogUp = N3.frac (579897373985) (549755813888) := by simp only [q11EdgeS005G030082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1159794747970 : Int) * 549755813888 = (579897373985 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G030082P05LogArgument / pow2z q11EdgeS005G030082P05LogK)) = q11EdgeS005G030082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G030082P05LogY_exact : logCoordinate q11EdgeS005G030082P05LogDown = q11EdgeS005G030082P05LogY := by
  have hBridge1 : q11EdgeS005G030082P05LogDown = N3.frac (1159794747969) (1099511627776) := by simp only [q11EdgeS005G030082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1159794747969 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60283120193 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G030082P05LogDown - (1 : Rat)) = N3.frac (60283120193) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1159794747969 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259306375745 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G030082P05LogDown + (1 : Rat)) = N3.frac (2259306375745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60283120193 : Int) * 1099511627776 * (2259306375745 : Int) = (60283120193 : Int) * 1099511627776 * (2259306375745 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G030082P05LogDown - (1 : Rat)) / (q11EdgeS005G030082P05LogDown + (1 : Rat))) = N3.frac (60283120193) (2259306375745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G030082P05LogDown = ((q11EdgeS005G030082P05LogDown - (1 : Rat)) / (q11EdgeS005G030082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G030082P05LogDown = N3.frac (60283120193) (2259306375745) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (60283120193 : Int) * 2259306375745 = (60283120193 : Int) * 2259306375745 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G030082P05LogDown = q11EdgeS005G030082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G030082P05LogH0 : Rat := ((2402080782625319364840737859610526322323600767824000875708335382072263687875083093472460298505424284519714399010002801279455612 : Rat) / 2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125)
def q11EdgeS005G030082P05LogH1 : Rat := ((156891195331460036119788484346423719447340657693202109651457524634769587964593547763831303664743704263 : Rat) / 470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125)
def q11EdgeS005G030082P05LogH2 : Rat := ((18443142161970651805468708205607887383873107677785967769329943911546561542112 : Rat) / 92168814603633749121493728415629815254905694107773230913023250210243195203125)
def q11EdgeS005G030082P05LogH3 : Rat := ((2580930208091779969750157263731971644352391924705263 : Rat) / 18056507233575844119935695822346274626707843493683125)
def q11EdgeS005G030082P05LogH4 : Rat := ((56181824785523911526570516 : Rat) / 505342064648718705306197475)
def q11EdgeS005G030082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P05LogP1 : Rat := ((3634054580203684357249 : Rat) / 5104465299482007124305025)
def q11EdgeS005G030082P05LogP2 : Rat := ((13206352691899376542711656618227938258848001 : Rat) / 26055565993615936681003890075535749822089240250625)
def q11EdgeS005G030082P05LogP3 : Rat := ((47992606487782185683838986792944602087347558139522491270873509249 : Rat) / 132999732472775972758288208391962215375044291641808414015906565959946890625)
def q11EdgeS005G030082P05LogP4 : Rat := ((174407751422837909131933603799984956453531274832973439550846193785287894306163621696001 : Rat) / 678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625)
def q11EdgeS005G030082P05LogP5 : Rat := ((633807287881189751026331241886289698561600046291112635268779518267395871157084294717911385838755954958661249 : Rat) / 3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625)
def q11EdgeS005G030082P05LogP6 : Rat := ((2303290277491112740618110791689163535342778923949359350756191662825607554786482462795362812224008486012102470036496530868088544001 : Rat) / 17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625)
theorem q11EdgeS005G030082P05LogH6_exact : hsum (q11EdgeS005G030082P05LogY ^ 2) 6 0 = q11EdgeS005G030082P05LogH6 := by
  have hBridge1 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge8 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G030082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G030082P05LogH5_exact : hsum (q11EdgeS005G030082P05LogY ^ 2) 5 1 = q11EdgeS005G030082P05LogH5 := by
  have hBridge1 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge8 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3634054580203684357249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5104465299482007124305025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH6)) = q11EdgeS005G030082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 5 0 q11EdgeS005G030082P05LogH6 q11EdgeS005G030082P05LogH5 q11EdgeS005G030082P05LogH6_exact hBridge32
theorem q11EdgeS005G030082P05LogH4_exact : hsum (q11EdgeS005G030082P05LogY ^ 2) 4 2 = q11EdgeS005G030082P05LogH4 := by
  have hBridge1 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge8 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogH4 = N3.frac (56181824785523911526570516) (505342064648718705306197475) := by simp only [q11EdgeS005G030082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56149118294302078367355275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3634054580203684357249 : Int) * (1 : Int) * (56149118294302078367355275 : Int) = (3634054580203684357249 : Int) * 5104465299482007124305025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH5) = N3.frac (3634054580203684357249) (56149118294302078367355275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56149118294302078367355275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (505342064648718705306197475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56149118294302078367355275 + (3634054580203684357249 : Int) * 9) * (505342064648718705306197475 : Int) = (56181824785523911526570516 : Int) * 9 * 56149118294302078367355275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH5)) = N3.frac (56181824785523911526570516) (505342064648718705306197475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505342064648718705306197475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (505342064648718705306197475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56181824785523911526570516 : Int) * 505342064648718705306197475 = (56181824785523911526570516 : Int) * 505342064648718705306197475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH5)) = q11EdgeS005G030082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 4 1 q11EdgeS005G030082P05LogH5 q11EdgeS005G030082P05LogH4 q11EdgeS005G030082P05LogH5_exact hBridge32
theorem q11EdgeS005G030082P05LogH3_exact : hsum (q11EdgeS005G030082P05LogY ^ 2) 3 3 = q11EdgeS005G030082P05LogH3 := by
  have hBridge1 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge8 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogH3 = N3.frac (2580930208091779969750157263731971644352391924705263) (18056507233575844119935695822346274626707843493683125) := by simp only [q11EdgeS005G030082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P05LogH4 = N3.frac (56181824785523911526570516) (505342064648718705306197475) := by simp only [q11EdgeS005G030082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (505342064648718705306197475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2579501033367977731419385117478039232386834784811875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3634054580203684357249 : Int) * (56181824785523911526570516 : Int) * (2579501033367977731419385117478039232386834784811875 : Int) = (204167817686034047253163750561773137936734270484 : Int) * 5104465299482007124305025 * 505342064648718705306197475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH4) = N3.frac (204167817686034047253163750561773137936734270484) (2579501033367977731419385117478039232386834784811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2579501033367977731419385117478039232386834784811875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18056507233575844119935695822346274626707843493683125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2579501033367977731419385117478039232386834784811875 + (204167817686034047253163750561773137936734270484 : Int) * 7) * (18056507233575844119935695822346274626707843493683125 : Int) = (2580930208091779969750157263731971644352391924705263 : Int) * 7 * 2579501033367977731419385117478039232386834784811875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH4)) = N3.frac (2580930208091779969750157263731971644352391924705263) (18056507233575844119935695822346274626707843493683125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18056507233575844119935695822346274626707843493683125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18056507233575844119935695822346274626707843493683125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2580930208091779969750157263731971644352391924705263 : Int) * 18056507233575844119935695822346274626707843493683125 = (2580930208091779969750157263731971644352391924705263 : Int) * 18056507233575844119935695822346274626707843493683125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH4)) = q11EdgeS005G030082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 3 2 q11EdgeS005G030082P05LogH4 q11EdgeS005G030082P05LogH3 q11EdgeS005G030082P05LogH4_exact hBridge32
theorem q11EdgeS005G030082P05LogH2_exact : hsum (q11EdgeS005G030082P05LogY ^ 2) 2 4 = q11EdgeS005G030082P05LogH2 := by
  have hBridge1 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge8 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogH2 = N3.frac (18443142161970651805468708205607887383873107677785967769329943911546561542112) (92168814603633749121493728415629815254905694107773230913023250210243195203125) := by simp only [q11EdgeS005G030082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P05LogH3 = N3.frac (2580930208091779969750157263731971644352391924705263) (18056507233575844119935695822346274626707843493683125) := by simp only [q11EdgeS005G030082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18056507233575844119935695822346274626707843493683125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (92168814603633749121493728415629815254905694107773230913023250210243195203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3634054580203684357249 : Int) * (2580930208091779969750157263731971644352391924705263 : Int) * (92168814603633749121493728415629815254905694107773230913023250210243195203125 : Int) = (9379241243901981169962522481924332891968856231321586725293869497922501487 : Int) * 5104465299482007124305025 * 18056507233575844119935695822346274626707843493683125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH3) = N3.frac (9379241243901981169962522481924332891968856231321586725293869497922501487) (92168814603633749121493728415629815254905694107773230913023250210243195203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (92168814603633749121493728415629815254905694107773230913023250210243195203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (92168814603633749121493728415629815254905694107773230913023250210243195203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 92168814603633749121493728415629815254905694107773230913023250210243195203125 + (9379241243901981169962522481924332891968856231321586725293869497922501487 : Int) * 5) * (92168814603633749121493728415629815254905694107773230913023250210243195203125 : Int) = (18443142161970651805468708205607887383873107677785967769329943911546561542112 : Int) * 5 * 92168814603633749121493728415629815254905694107773230913023250210243195203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH3)) = N3.frac (18443142161970651805468708205607887383873107677785967769329943911546561542112) (92168814603633749121493728415629815254905694107773230913023250210243195203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92168814603633749121493728415629815254905694107773230913023250210243195203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (92168814603633749121493728415629815254905694107773230913023250210243195203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18443142161970651805468708205607887383873107677785967769329943911546561542112 : Int) * 92168814603633749121493728415629815254905694107773230913023250210243195203125 = (18443142161970651805468708205607887383873107677785967769329943911546561542112 : Int) * 92168814603633749121493728415629815254905694107773230913023250210243195203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH3)) = q11EdgeS005G030082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 2 3 q11EdgeS005G030082P05LogH3 q11EdgeS005G030082P05LogH2 q11EdgeS005G030082P05LogH3_exact hBridge32
theorem q11EdgeS005G030082P05LogH1_exact : hsum (q11EdgeS005G030082P05LogY ^ 2) 1 5 = q11EdgeS005G030082P05LogH1 := by
  have hBridge1 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge8 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogH1 = N3.frac (156891195331460036119788484346423719447340657693202109651457524634769587964593547763831303664743704263) (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125) := by simp only [q11EdgeS005G030082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P05LogH2 = N3.frac (18443142161970651805468708205607887383873107677785967769329943911546561542112) (92168814603633749121493728415629815254905694107773230913023250210243195203125) := by simp only [q11EdgeS005G030082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (92168814603633749121493728415629815254905694107773230913023250210243195203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3634054580203684357249 : Int) * (18443142161970651805468708205607887383873107677785967769329943911546561542112 : Int) * (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 : Int) = (67023385247057128576161752565471400045529859774400230497391868043386296776396558770201104965969888 : Int) * 5104465299482007124305025 * 92168814603633749121493728415629815254905694107773230913023250210243195203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH2) = N3.frac (67023385247057128576161752565471400045529859774400230497391868043386296776396558770201104965969888) (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 + (67023385247057128576161752565471400045529859774400230497391868043386296776396558770201104965969888 : Int) * 3) * (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 : Int) = (156891195331460036119788484346423719447340657693202109651457524634769587964593547763831303664743704263 : Int) * 3 * 470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH2)) = N3.frac (156891195331460036119788484346423719447340657693202109651457524634769587964593547763831303664743704263) (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (156891195331460036119788484346423719447340657693202109651457524634769587964593547763831303664743704263 : Int) * 470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 = (156891195331460036119788484346423719447340657693202109651457524634769587964593547763831303664743704263 : Int) * 470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH2)) = q11EdgeS005G030082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 1 4 q11EdgeS005G030082P05LogH2 q11EdgeS005G030082P05LogH1 q11EdgeS005G030082P05LogH2_exact hBridge32
theorem q11EdgeS005G030082P05LogH0_exact : hsum (q11EdgeS005G030082P05LogY ^ 2) 0 6 = q11EdgeS005G030082P05LogH0 := by
  have hBridge1 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge6 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge8 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G030082P05LogH0 = N3.frac (2402080782625319364840737859610526322323600767824000875708335382072263687875083093472460298505424284519714399010002801279455612) (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125) := by simp only [q11EdgeS005G030082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G030082P05LogH1 = N3.frac (156891195331460036119788484346423719447340657693202109651457524634769587964593547763831303664743704263) (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125) := by simp only [q11EdgeS005G030082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3634054580203684357249 : Int) * (156891195331460036119788484346423719447340657693202109651457524634769587964593547763831303664743704263 : Int) * (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 : Int) = (570151166987923244627198517136168865682176599057632844809126219815455193708701687091380710376041203339739734125128496252487 : Int) * 5104465299482007124305025 * 470472515838638936973636967781574744141885383500283128262880398300178605003451453615183307679333203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH1) = N3.frac (570151166987923244627198517136168865682176599057632844809126219815455193708701687091380710376041203339739734125128496252487) (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 + (570151166987923244627198517136168865682176599057632844809126219815455193708701687091380710376041203339739734125128496252487 : Int) * 1) * (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 : Int) = (2402080782625319364840737859610526322323600767824000875708335382072263687875083093472460298505424284519714399010002801279455612 : Int) * 1 * 2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH1)) = N3.frac (2402080782625319364840737859610526322323600767824000875708335382072263687875083093472460298505424284519714399010002801279455612) (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2402080782625319364840737859610526322323600767824000875708335382072263687875083093472460298505424284519714399010002801279455612 : Int) * 2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 = (2402080782625319364840737859610526322323600767824000875708335382072263687875083093472460298505424284519714399010002801279455612 : Int) * 2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G030082P05LogY ^ 2) * q11EdgeS005G030082P05LogH1)) = q11EdgeS005G030082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 0 5 q11EdgeS005G030082P05LogH1 q11EdgeS005G030082P05LogH0 q11EdgeS005G030082P05LogH1_exact hBridge32
theorem q11EdgeS005G030082P05LogP0_exact : (q11EdgeS005G030082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P05LogP0 := by
  have hBridge1 : q11EdgeS005G030082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G030082P05LogP1_exact : (q11EdgeS005G030082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P05LogP1 := by
  have hBridge1 : q11EdgeS005G030082P05LogP1 = N3.frac (3634054580203684357249) (5104465299482007124305025) := by simp only [q11EdgeS005G030082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge10 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3634054580203684357249 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 1 * 5104465299482007124305025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P05LogP0 * (q11EdgeS005G030082P05LogY ^ 2)) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3634054580203684357249 : Int) * 5104465299482007124305025 = (3634054580203684357249 : Int) * 5104465299482007124305025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P05LogP0 * (q11EdgeS005G030082P05LogY ^ 2)) = q11EdgeS005G030082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 0 q11EdgeS005G030082P05LogP0 q11EdgeS005G030082P05LogP1 q11EdgeS005G030082P05LogP0_exact hBridge19
theorem q11EdgeS005G030082P05LogP2_exact : (q11EdgeS005G030082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P05LogP2 := by
  have hBridge1 : q11EdgeS005G030082P05LogP2 = N3.frac (13206352691899376542711656618227938258848001) (26055565993615936681003890075535749822089240250625) := by simp only [q11EdgeS005G030082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P05LogP1 = N3.frac (3634054580203684357249) (5104465299482007124305025) := by simp only [q11EdgeS005G030082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge10 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge9.trans hBridge8
  have hInt11 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26055565993615936681003890075535749822089240250625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3634054580203684357249 : Int) * (3634054580203684357249 : Int) * (26055565993615936681003890075535749822089240250625 : Int) = (13206352691899376542711656618227938258848001 : Int) * 5104465299482007124305025 * 5104465299482007124305025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P05LogP1 * (q11EdgeS005G030082P05LogY ^ 2)) = N3.frac (13206352691899376542711656618227938258848001) (26055565993615936681003890075535749822089240250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26055565993615936681003890075535749822089240250625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26055565993615936681003890075535749822089240250625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13206352691899376542711656618227938258848001 : Int) * 26055565993615936681003890075535749822089240250625 = (13206352691899376542711656618227938258848001 : Int) * 26055565993615936681003890075535749822089240250625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P05LogP1 * (q11EdgeS005G030082P05LogY ^ 2)) = q11EdgeS005G030082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 1 q11EdgeS005G030082P05LogP1 q11EdgeS005G030082P05LogP2 q11EdgeS005G030082P05LogP1_exact hBridge19
theorem q11EdgeS005G030082P05LogP3_exact : (q11EdgeS005G030082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P05LogP3 := by
  have hBridge1 : q11EdgeS005G030082P05LogP3 = N3.frac (47992606487782185683838986792944602087347558139522491270873509249) (132999732472775972758288208391962215375044291641808414015906565959946890625) := by simp only [q11EdgeS005G030082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P05LogP2 = N3.frac (13206352691899376542711656618227938258848001) (26055565993615936681003890075535749822089240250625) := by simp only [q11EdgeS005G030082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge10 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge9.trans hBridge8
  have hInt11 : (26055565993615936681003890075535749822089240250625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (132999732472775972758288208391962215375044291641808414015906565959946890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13206352691899376542711656618227938258848001 : Int) * (3634054580203684357249 : Int) * (132999732472775972758288208391962215375044291641808414015906565959946890625 : Int) = (47992606487782185683838986792944602087347558139522491270873509249 : Int) * 26055565993615936681003890075535749822089240250625 * 5104465299482007124305025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P05LogP2 * (q11EdgeS005G030082P05LogY ^ 2)) = N3.frac (47992606487782185683838986792944602087347558139522491270873509249) (132999732472775972758288208391962215375044291641808414015906565959946890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132999732472775972758288208391962215375044291641808414015906565959946890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (132999732472775972758288208391962215375044291641808414015906565959946890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47992606487782185683838986792944602087347558139522491270873509249 : Int) * 132999732472775972758288208391962215375044291641808414015906565959946890625 = (47992606487782185683838986792944602087347558139522491270873509249 : Int) * 132999732472775972758288208391962215375044291641808414015906565959946890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P05LogP2 * (q11EdgeS005G030082P05LogY ^ 2)) = q11EdgeS005G030082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 2 q11EdgeS005G030082P05LogP2 q11EdgeS005G030082P05LogP3 q11EdgeS005G030082P05LogP2_exact hBridge19
theorem q11EdgeS005G030082P05LogP4_exact : (q11EdgeS005G030082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P05LogP4 := by
  have hBridge1 : q11EdgeS005G030082P05LogP4 = N3.frac (174407751422837909131933603799984956453531274832973439550846193785287894306163621696001) (678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625) := by simp only [q11EdgeS005G030082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P05LogP3 = N3.frac (47992606487782185683838986792944602087347558139522491270873509249) (132999732472775972758288208391962215375044291641808414015906565959946890625) := by simp only [q11EdgeS005G030082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge10 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge9.trans hBridge8
  have hInt11 : (132999732472775972758288208391962215375044291641808414015906565959946890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47992606487782185683838986792944602087347558139522491270873509249 : Int) * (3634054580203684357249 : Int) * (678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625 : Int) = (174407751422837909131933603799984956453531274832973439550846193785287894306163621696001 : Int) * 132999732472775972758288208391962215375044291641808414015906565959946890625 * 5104465299482007124305025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P05LogP3 * (q11EdgeS005G030082P05LogY ^ 2)) = N3.frac (174407751422837909131933603799984956453531274832973439550846193785287894306163621696001) (678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (174407751422837909131933603799984956453531274832973439550846193785287894306163621696001 : Int) * 678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625 = (174407751422837909131933603799984956453531274832973439550846193785287894306163621696001 : Int) * 678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P05LogP3 * (q11EdgeS005G030082P05LogY ^ 2)) = q11EdgeS005G030082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 3 q11EdgeS005G030082P05LogP3 q11EdgeS005G030082P05LogP4 q11EdgeS005G030082P05LogP3_exact hBridge19
theorem q11EdgeS005G030082P05LogP5_exact : (q11EdgeS005G030082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P05LogP5 := by
  have hBridge1 : q11EdgeS005G030082P05LogP5 = N3.frac (633807287881189751026331241886289698561600046291112635268779518267395871157084294717911385838755954958661249) (3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625) := by simp only [q11EdgeS005G030082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P05LogP4 = N3.frac (174407751422837909131933603799984956453531274832973439550846193785287894306163621696001) (678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625) := by simp only [q11EdgeS005G030082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge10 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge9.trans hBridge8
  have hInt11 : (678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174407751422837909131933603799984956453531274832973439550846193785287894306163621696001 : Int) * (3634054580203684357249 : Int) * (3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625 : Int) = (633807287881189751026331241886289698561600046291112635268779518267395871157084294717911385838755954958661249 : Int) * 678892519247675233728191872700685056481797090187998742082078496825654552674533122099831612812890625 * 5104465299482007124305025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P05LogP4 * (q11EdgeS005G030082P05LogY ^ 2)) = N3.frac (633807287881189751026331241886289698561600046291112635268779518267395871157084294717911385838755954958661249) (3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (633807287881189751026331241886289698561600046291112635268779518267395871157084294717911385838755954958661249 : Int) * 3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625 = (633807287881189751026331241886289698561600046291112635268779518267395871157084294717911385838755954958661249 : Int) * 3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P05LogP4 * (q11EdgeS005G030082P05LogY ^ 2)) = q11EdgeS005G030082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 4 q11EdgeS005G030082P05LogP4 q11EdgeS005G030082P05LogP5 q11EdgeS005G030082P05LogP4_exact hBridge19
theorem q11EdgeS005G030082P05LogP6_exact : (q11EdgeS005G030082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P05LogP6 := by
  have hBridge1 : q11EdgeS005G030082P05LogP6 = N3.frac (2303290277491112740618110791689163535342778923949359350756191662825607554786482462795362812224008486012102470036496530868088544001) (17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625) := by simp only [q11EdgeS005G030082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G030082P05LogP5 = N3.frac (633807287881189751026331241886289698561600046291112635268779518267395871157084294717911385838755954958661249) (3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625) := by simp only [q11EdgeS005G030082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge8 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge10 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge9.trans hBridge8
  have hInt11 : (3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (633807287881189751026331241886289698561600046291112635268779518267395871157084294717911385838755954958661249 : Int) * (3634054580203684357249 : Int) * (17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625 : Int) = (2303290277491112740618110791689163535342778923949359350756191662825607554786482462795362812224008486012102470036496530868088544001 : Int) * 3465383306577678847902035585993347984787761314898907998360066747261830061589284836631123979502234117339645972981064462890625 * 5104465299482007124305025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G030082P05LogP5 * (q11EdgeS005G030082P05LogY ^ 2)) = N3.frac (2303290277491112740618110791689163535342778923949359350756191662825607554786482462795362812224008486012102470036496530868088544001) (17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2303290277491112740618110791689163535342778923949359350756191662825607554786482462795362812224008486012102470036496530868088544001 : Int) * 17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625 = (2303290277491112740618110791689163535342778923949359350756191662825607554786482462795362812224008486012102470036496530868088544001 : Int) * 17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G030082P05LogP5 * (q11EdgeS005G030082P05LogY ^ 2)) = q11EdgeS005G030082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05LogY ^ 2) 5 q11EdgeS005G030082P05LogP5 q11EdgeS005G030082P05LogP6 q11EdgeS005G030082P05LogP5_exact hBridge19
def q11EdgeS005G030082P05LogPositive : QI := ⟨((29344283965 : Rat) / 549755813888), ((58688567931 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082P05LogPositive_exact : logPos q11EdgeS005G030082P05LogArgument q11EdgeS005G030082P05LogK = q11EdgeS005G030082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G030082P05LogArgument q11EdgeS005G030082P05LogK q11EdgeS005G030082P05LogDown q11EdgeS005G030082P05LogUp q11EdgeS005G030082P05LogY q11EdgeS005G030082P05LogH0 q11EdgeS005G030082P05LogP6 q11EdgeS005G030082P05LogPositive
    q11EdgeS005G030082P05LogDown_exact q11EdgeS005G030082P05LogUp_exact q11EdgeS005G030082P05LogY_exact q11EdgeS005G030082P05LogH0_exact q11EdgeS005G030082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P05LogDown = N3.frac (1159794747969) (1099511627776) := by simp only [q11EdgeS005G030082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P05LogUp = N3.frac (579897373985) (549755813888) := by simp only [q11EdgeS005G030082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P05LogY = N3.frac (60283120193) (2259306375745) := by simp only [q11EdgeS005G030082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G030082P05LogH0 = N3.frac (2402080782625319364840737859610526322323600767824000875708335382072263687875083093472460298505424284519714399010002801279455612) (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125) := by simp only [q11EdgeS005G030082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P05LogP6 = N3.frac (2303290277491112740618110791689163535342778923949359350756191662825607554786482462795362812224008486012102470036496530868088544001) (17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625) := by simp only [q11EdgeS005G030082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1159794747969 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G030082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2259306375745 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2259306375745 ≤ (60283120193 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G030082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60283120193 : Int) * (2402080782625319364840737859610526322323600767824000875708335382072263687875083093472460298505424284519714399010002801279455612 : Int) * (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 : Int) = (144804924532297633355704618693706918456623884127281331860462835849416849307763070893662577910223150406162972393552759078796116839804373116 : Int) * 2259306375745 * 2401510631458331441596110661093390153457918591224943242863526255852448232681374391785368917795048243316374659275877672783203125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0) = N3.frac (144804924532297633355704618693706918456623884127281331860462835849416849307763070893662577910223150406162972393552759078796116839804373116) (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (144804924532297633355704618693706918456623884127281331860462835849416849307763070893662577910223150406162972393552759078796116839804373116 : Int) * (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 : Int) = (289609849064595266711409237387413836913247768254562663720925671698833698615526141787325155820446300812325944787105518157592233679608746232 : Int) * 1 * 5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) = N3.frac (289609849064595266711409237387413836913247768254562663720925671698833698615526141787325155820446300812325944787105518157592233679608746232) (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39964709703408865991223449819861740542757941909655366651698621456090530221100683127076862302525982325327813489374196964615174113284584082761031852809996337890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60283120193 : Int) * (2303290277491112740618110791689163535342778923949359350756191662825607554786482462795362812224008486012102470036496530868088544001 : Int) * (39964709703408865991223449819861740542757941909655366651698621456090530221100683127076862302525982325327813489374196964615174113284584082761031852809996337890625 : Int) = (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193 : Int) * 2259306375745 * 17688928837829979569300385407327925330312334261692453121475277508828986718113026181357390184593590870474832476348165383163578646046939070605712890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) = N3.frac (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193) (39964709703408865991223449819861740542757941909655366651698621456090530221100683127076862302525982325327813489374196964615174113284584082761031852809996337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2259306375745 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (60283120193 : Int) * (60283120193 : Int) * (5104465299482007124305025 : Int) = (3634054580203684357249 : Int) * 2259306375745 * 2259306375745 := by decide +kernel
  have hBridge36 : (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) = N3.frac (3634054580203684357249) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G030082P05LogY ^ 2) = (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogY) := pow_two q11EdgeS005G030082P05LogY
  have hBridge38 : (q11EdgeS005G030082P05LogY ^ 2) = N3.frac (3634054580203684357249) (5104465299482007124305025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5104465299482007124305025 - (3634054580203684357249 : Int) * 1) * (5104465299482007124305025 : Int) = (5100831244901803439947776 : Int) * 1 * 5104465299482007124305025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2)) = N3.frac (5100831244901803439947776) (5104465299482007124305025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39964709703408865991223449819861740542757941909655366651698621456090530221100683127076862302525982325327813489374196964615174113284584082761031852809996337890625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5104465299482007124305025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39936257372396071816280554997729738051075300035829777364084639409236758075952069848942486369606772373891816286500671050446546948288849555510189149388800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5100831244901803439947776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193 : Int) * 5104465299482007124305025 * (39936257372396071816280554997729738051075300035829777364084639409236758075952069848942486369606772373891816286500671050446546948288849555510189149388800000000000 : Int) = (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193 : Int) * 39964709703408865991223449819861740542757941909655366651698621456090530221100683127076862302525982325327813489374196964615174113284584082761031852809996337890625 * (5100831244901803439947776 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))) = N3.frac (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193) (39936257372396071816280554997729738051075300035829777364084639409236758075952069848942486369606772373891816286500671050446546948288849555510189149388800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (39936257372396071816280554997729738051075300035829777364084639409236758075952069848942486369606772373891816286500671050446546948288849555510189149388800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193 : Int) * (19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000 : Int) = (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193 : Int) * 1 * 39936257372396071816280554997729738051075300035829777364084639409236758075952069848942486369606772373891816286500671050446546948288849555510189149388800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2)))) = N3.frac (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193) (19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G030082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G030082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G030082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G030082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((579897373985 : Int) * 1099511627776 - (1159794747969 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G030082P05LogUp - q11EdgeS005G030082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1159794747969 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1159794747969 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1159794747969 : Int) = (1 : Int) * 1099511627776 * (1159794747969 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G030082P05LogUp - q11EdgeS005G030082P05LogDown) / q11EdgeS005G030082P05LogDown) = N3.frac (1) (1159794747969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((289609849064595266711409237387413836913247768254562663720925671698833698615526141787325155820446300812325944787105518157592233679608746232 : Int) * 19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000 - (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193 : Int) * 5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125) * (419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 : Int) = (22382590408181558615042911169076702370316350805653915324334311748023501487156860416420741598540154215213727121383083972136403381221352856241744808702077864989099 : Int) * 5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 * 19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) = N3.frac (22382590408181558615042911169076702370316350805653915324334311748023501487156860416420741598540154215213727121383083972136403381221352856241744808702077864989099) (419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G030082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((22382590408181558615042911169076702370316350805653915324334311748023501487156860416420741598540154215213727121383083972136403381221352856241744808702077864989099 : Int) * 1 + (0 : Int) * 419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000) * (419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 : Int) = (22382590408181558615042911169076702370316350805653915324334311748023501487156860416420741598540154215213727121383083972136403381221352856241744808702077864989099 : Int) * 419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) + ((q11EdgeS005G030082P05LogK : Rat) * L2.lo)) = N3.frac (22382590408181558615042911169076702370316350805653915324334311748023501487156860416420741598540154215213727121383083972136403381221352856241744808702077864989099) (419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7624194589275613710380833226839313627932557279567502951325249341763381087227213334798111034197656544106619472877400836903431690127871278779217928519680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((289609849064595266711409237387413836913247768254562663720925671698833698615526141787325155820446300812325944787105518157592233679608746232 : Int) * 19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000 + (138849524637365071831995205967988230896701545327066435986983947449060630223442354756379507172342393202519532453842301466948516326178652112193 : Int) * 5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125) * (7624194589275613710380833226839313627932557279567502951325249341763381087227213334798111034197656544106619472877400836903431690127871278779217928519680000000000 : Int) = (406956189239664702197719840069927916132002717387444018581741393668368941792912476532387055780449692999666662229481172484404068077867809415519681716392386430931 : Int) * 5425748281073209193297489915802863286584279431711682678077320840760644412064586440470055549581303283314547350861142430999783679455908203125 * 19968128686198035908140277498864869025537650017914888682042319704618379037976034924471243184803386186945908143250335525223273474144424777755094574694400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) = N3.frac (406956189239664702197719840069927916132002717387444018581741393668368941792912476532387055780449692999666662229481172484404068077867809415519681716392386430931) (7624194589275613710380833226839313627932557279567502951325249341763381087227213334798111034197656544106619472877400836903431690127871278779217928519680000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7624194589275613710380833226839313627932557279567502951325249341763381087227213334798111034197656544106619472877400836903431690127871278779217928519680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1159794747969 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((406956189239664702197719840069927916132002717387444018581741393668368941792912476532387055780449692999666662229481172484404068077867809415519681716392386430931 : Int) * 1159794747969 + (1 : Int) * 7624194589275613710380833226839313627932557279567502951325249341763381087227213334798111034197656544106619472877400836903431690127871278779217928519680000000000) * (83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 : Int) = (4476518081708622915986138097888560907347052332451628086350347432840407184299173545219989152130467695722457903291477276217729152609946557104079459346236250740241 : Int) * 7624194589275613710380833226839313627932557279567502951325249341763381087227213334798111034197656544106619472877400836903431690127871278779217928519680000000000 * 1159794747969 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) + ((q11EdgeS005G030082P05LogUp - q11EdgeS005G030082P05LogDown) / q11EdgeS005G030082P05LogDown)) = N3.frac (4476518081708622915986138097888560907347052332451628086350347432840407184299173545219989152130467695722457903291477276217729152609946557104079459346236250740241) (83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G030082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((4476518081708622915986138097888560907347052332451628086350347432840407184299173545219989152130467695722457903291477276217729152609946557104079459346236250740241 : Int) * 1 + (0 : Int) * 83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000) * (83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 : Int) = (4476518081708622915986138097888560907347052332451628086350347432840407184299173545219989152130467695722457903291477276217729152609946557104079459346236250740241 : Int) * 83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) + ((q11EdgeS005G030082P05LogUp - q11EdgeS005G030082P05LogDown) / q11EdgeS005G030082P05LogDown)) + ((q11EdgeS005G030082P05LogK : Rat) * L2.hi)) = N3.frac (4476518081708622915986138097888560907347052332451628086350347432840407184299173545219989152130467695722457903291477276217729152609946557104079459346236250740241) (83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 : Nat) := by decide +kernel
  have hInt113 : (58688567930 : Int) * 419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 ≤ (22382590408181558615042911169076702370316350805653915324334311748023501487156860416420741598540154215213727121383083972136403381221352856241744808702077864989099 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (22382590408181558615042911169076702370316350805653915324334311748023501487156860416420741598540154215213727121383083972136403381221352856241744808702077864989099 : Int) * 1099511627776 < ((58688567930 : Int)+1) * 419330702410158754070945827476162249536290650376212662322888713796985959797496733413896106880871109925864071008257046029688742957032920332856986068582400000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) + ((q11EdgeS005G030082P05LogK : Rat) * L2.lo))) = N3.frac (58688567930) 1099511627776 := root129_rdn_cert (58688567930 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 : Nat) := by decide +kernel
  have hInt117 : ((58688567931 : Int)-1) * 83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 < (4476518081708622915986138097888560907347052332451628086350347432840407184299173545219989152130467695722457903291477276217729152609946557104079459346236250740241 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (4476518081708622915986138097888560907347052332451628086350347432840407184299173545219989152130467695722457903291477276217729152609946557104079459346236250740241 : Int) * 1099511627776 ≤ (58688567931 : Int) * 83866140482031750814189165495232449907258130075242532464577742759397191959499346682779221376174221985172814201651409205937748591406584066571397213716480000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) + ((q11EdgeS005G030082P05LogUp - q11EdgeS005G030082P05LogDown) / q11EdgeS005G030082P05LogDown)) + ((q11EdgeS005G030082P05LogK : Rat) * L2.hi))) = N3.frac (58688567931) 1099511627776 := root129_rup_cert (58688567931 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G030082P05LogPositive.lo = N3.frac (29344283965) (549755813888) := by simp only [q11EdgeS005G030082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G030082P05LogPositive.hi = N3.frac (58688567931) (1099511627776) := by simp only [q11EdgeS005G030082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (58688567930 : Int) * 549755813888 = (29344283965 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) + ((q11EdgeS005G030082P05LogK : Rat) * L2.lo))) = q11EdgeS005G030082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (58688567931 : Int) * 1099511627776 = (58688567931 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G030082P05LogY * q11EdgeS005G030082P05LogP6) / ((1 : Rat) - (q11EdgeS005G030082P05LogY ^ 2))))) + ((q11EdgeS005G030082P05LogUp - q11EdgeS005G030082P05LogDown) / q11EdgeS005G030082P05LogDown)) + ((q11EdgeS005G030082P05LogK : Rat) * L2.hi))) = q11EdgeS005G030082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G030082P05LogValue : QI := ⟨((29344283965 : Rat) / 549755813888), ((58688567931 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G030082P05LogValue_exact : logI q11EdgeS005G030082P05LogArgument = q11EdgeS005G030082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G030082P05LogArgument q11EdgeS005G030082P05LogK q11EdgeS005G030082P05LogPositive q11EdgeS005G030082P05LogValue q11EdgeS005G030082P05LogK_exact q11EdgeS005G030082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P05LogArgument = N3.frac (144562780441810679014922706081792043326847849) (137048782396810947967854806326715847006250000) := by simp only [q11EdgeS005G030082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (137048782396810947967854806326715847006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 137048782396810947967854806326715847006250000 < (144562780441810679014922706081792043326847849 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G030082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P05LogPositive.lo = N3.frac (29344283965) (549755813888) := by simp only [q11EdgeS005G030082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G030082P05LogPositive.hi = N3.frac (58688567931) (1099511627776) := by simp only [q11EdgeS005G030082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G030082P05LogValue.lo = N3.frac (29344283965) (549755813888) := by simp only [q11EdgeS005G030082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G030082P05LogValue.hi = N3.frac (58688567931) (1099511627776) := by simp only [q11EdgeS005G030082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (29344283965 : Int) * 549755813888 = (29344283965 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G030082P05LogPositive.lo = q11EdgeS005G030082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (58688567931 : Int) * 1099511627776 = (58688567931 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G030082P05LogPositive.hi = q11EdgeS005G030082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G030082P05AtanMagnitude : Rat := ((10403919552831817682707 : Rat) / 6026710411162500000000)
def q11EdgeS005G030082P05AtanReduced : Rat := ((6026710411162500000000 : Rat) / 10403919552831817682707)
def q11EdgeS005G030082P05AtanRatio : Rat := ((1649501269493182317293 : Rat) / 26834549516826135365414)
def q11EdgeS005G030082P05AtanDown : Rat := ((67586222183 : Rat) / 1099511627776)
def q11EdgeS005G030082P05AtanUp : Rat := ((8448277773 : Rat) / 137438953472)
def q11EdgeS005G030082P05AtanIndex : Nat := 2
theorem q11EdgeS005G030082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G030082P05AtanArgument = q11EdgeS005G030082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G030082P05AtanArgument = N3.frac (-10403919552831817682707) (6026710411162500000000) := by simp only [q11EdgeS005G030082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-10403919552831817682707 : Int) * 1 < (0 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G030082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G030082P05AtanArgument) = N3.frac (10403919552831817682707) (6026710411162500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-10403919552831817682707) (6026710411162500000000))
  have hBridge8 : q11EdgeS005G030082P05AtanMagnitude = N3.frac (10403919552831817682707) (6026710411162500000000) := by simp only [q11EdgeS005G030082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10403919552831817682707 : Int) * 6026710411162500000000 = (10403919552831817682707 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G030082P05AtanArgument) = q11EdgeS005G030082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G030082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G030082P05AtanMagnitude = q11EdgeS005G030082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G030082P05AtanMagnitude = N3.frac (10403919552831817682707) (6026710411162500000000) := by simp only [q11EdgeS005G030082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 6026710411162500000000 < (10403919552831817682707 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (6026710411162500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 6026710411162500000000 * (10403919552831817682707 : Int) = (6026710411162500000000 : Int) * 1 * (10403919552831817682707 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G030082P05AtanMagnitude) = N3.frac (6026710411162500000000) (10403919552831817682707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G030082P05AtanReduced = N3.frac (6026710411162500000000) (10403919552831817682707) := by simp only [q11EdgeS005G030082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (6026710411162500000000 : Int) * 10403919552831817682707 = (6026710411162500000000 : Int) * 10403919552831817682707 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G030082P05AtanMagnitude) = q11EdgeS005G030082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G030082P05AtanIndex_exact : atIdx q11EdgeS005G030082P05AtanReduced = q11EdgeS005G030082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G030082P05AtanReduced = N3.frac (6026710411162500000000) (10403919552831817682707) := by simp only [q11EdgeS005G030082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (10403919552831817682707 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 10403919552831817682707 ≤ (6026710411162500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (10403919552831817682707 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 10403919552831817682707 ≤ (6026710411162500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G030082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10403919552831817682707 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (6026710411162500000000 : Int) * 8 < (5 : Int) * 10403919552831817682707 := by decide +kernel
  have hBridge37 : q11EdgeS005G030082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G030082P05AtanIndex]
theorem q11EdgeS005G030082P05AtanRatio_exact : (q11EdgeS005G030082P05AtanReduced - (q11EdgeS005G030082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G030082P05AtanReduced * ((q11EdgeS005G030082P05AtanIndex : Rat) / 4)) = q11EdgeS005G030082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G030082P05AtanReduced = N3.frac (6026710411162500000000) (10403919552831817682707) := by simp only [q11EdgeS005G030082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G030082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G030082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G030082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G030082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20807839105663635365414 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((6026710411162500000000 : Int) * 2 - (1 : Int) * 10403919552831817682707) * (20807839105663635365414 : Int) = (1649501269493182317293 : Int) * 10403919552831817682707 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G030082P05AtanReduced - ((q11EdgeS005G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1649501269493182317293) (20807839105663635365414) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6026710411162500000000 : Int) * (1 : Int) * (10403919552831817682707 : Int) = (3013355205581250000000 : Int) * 10403919552831817682707 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G030082P05AtanReduced * ((q11EdgeS005G030082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (3013355205581250000000) (10403919552831817682707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 10403919552831817682707 + (3013355205581250000000 : Int) * 1) * (10403919552831817682707 : Int) = (13417274758413067682707 : Int) * 1 * 10403919552831817682707 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G030082P05AtanReduced * ((q11EdgeS005G030082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13417274758413067682707) (10403919552831817682707) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20807839105663635365414 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10403919552831817682707 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26834549516826135365414 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13417274758413067682707 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1649501269493182317293 : Int) * 10403919552831817682707 * (26834549516826135365414 : Int) = (1649501269493182317293 : Int) * 20807839105663635365414 * (13417274758413067682707 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G030082P05AtanReduced - ((q11EdgeS005G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P05AtanReduced * ((q11EdgeS005G030082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1649501269493182317293) (26834549516826135365414) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G030082P05AtanRatio = N3.frac (1649501269493182317293) (26834549516826135365414) := by simp only [q11EdgeS005G030082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (26834549516826135365414 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (26834549516826135365414 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1649501269493182317293 : Int) * 26834549516826135365414 = (1649501269493182317293 : Int) * 26834549516826135365414 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G030082P05AtanReduced - ((q11EdgeS005G030082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G030082P05AtanReduced * ((q11EdgeS005G030082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G030082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G030082P05AtanDown_exact : rdn q11EdgeS005G030082P05AtanRatio = q11EdgeS005G030082P05AtanDown := by
  have hBridge1 : q11EdgeS005G030082P05AtanRatio = N3.frac (1649501269493182317293) (26834549516826135365414) := by simp only [q11EdgeS005G030082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (26834549516826135365414 : Nat) := by decide +kernel
  have hInt3 : (67586222183 : Int) * 26834549516826135365414 ≤ (1649501269493182317293 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1649501269493182317293 : Int) * 1099511627776 < ((67586222183 : Int)+1) * 26834549516826135365414 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G030082P05AtanRatio) = N3.frac (67586222183) 1099511627776 := root129_rdn_cert (67586222183 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67586222183 : Int) * 1099511627776 = (67586222183 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G030082P05AtanRatio) = q11EdgeS005G030082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G030082P05AtanUp_exact : rup q11EdgeS005G030082P05AtanRatio = q11EdgeS005G030082P05AtanUp := by
  have hBridge1 : q11EdgeS005G030082P05AtanRatio = N3.frac (1649501269493182317293) (26834549516826135365414) := by simp only [q11EdgeS005G030082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (26834549516826135365414 : Nat) := by decide +kernel
  have hInt3 : ((67586222184 : Int)-1) * 26834549516826135365414 < (1649501269493182317293 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1649501269493182317293 : Int) * 1099511627776 ≤ (67586222184 : Int) * 26834549516826135365414 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G030082P05AtanRatio) = N3.frac (67586222184) 1099511627776 := root129_rup_cert (67586222184 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G030082P05AtanUp = N3.frac (8448277773) (137438953472) := by simp only [q11EdgeS005G030082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (67586222184 : Int) * 137438953472 = (8448277773 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G030082P05AtanRatio) = q11EdgeS005G030082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G030082P05AtanH0 : Rat := ((8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G030082P05AtanH1 : Rat := ((2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G030082P05AtanH2 : Rat := ((1221130082681149204974154674506317453354374968117196183085038165404966569813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G030082P05AtanH3 : Rat := ((144264763450006513977042367511781441707195969844319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G030082P05AtanH4 : Rat := ((13257072938900192350198535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G030082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G030082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G030082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G030082P05AtanP1 : Rat := ((4567897428969841285489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G030082P05AtanP2 : Rat := ((20865686921589286212047425763622956001969121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G030082P05AtanP3 : Rat := ((95312317642817342787012467246456255524377295854180608325923385169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G030082P05AtanP4 : Rat := ((435376890709782183456234467015201104892486484071474198206925008312117997487229437512641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G030082P05AtanP5 : Rat := ((1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G030082P05AtanP6 : Rat := ((9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G030082P05AtanH6_exact : hsum (-q11EdgeS005G030082P05AtanDown ^ 2) 6 0 = q11EdgeS005G030082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge8 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (-4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G030082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G030082P05AtanH5_exact : hsum (-q11EdgeS005G030082P05AtanDown ^ 2) 5 1 = q11EdgeS005G030082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge8 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (-4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G030082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4567897428969841285489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH6)) = q11EdgeS005G030082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P05AtanDown ^ 2) 5 0 q11EdgeS005G030082P05AtanH6 q11EdgeS005G030082P05AtanH5 q11EdgeS005G030082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d719d2609073c9bc : q11EdgeS005G030082P05AtanH4 = N3.frac (13257072938900192350198535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanH4_exact : hsum (-q11EdgeS005G030082P05AtanDown ^ 2) 4 2 = q11EdgeS005G030082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge8 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (-4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P05AtanH4 = N3.frac (13257072938900192350198535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d719d2609073c9bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G030082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4567897428969841285489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4567897428969841285489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH5) = N3.frac (-4567897428969841285489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4567897428969841285489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13257072938900192350198535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH5)) = N3.frac (13257072938900192350198535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13257072938900192350198535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13257072938900192350198535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH5)) = q11EdgeS005G030082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P05AtanDown ^ 2) 4 1 q11EdgeS005G030082P05AtanH5 q11EdgeS005G030082P05AtanH4 q11EdgeS005G030082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dcb964147a3123eb : q11EdgeS005G030082P05AtanH3 = N3.frac (144264763450006513977042367511781441707195969844319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanH3_exact : hsum (-q11EdgeS005G030082P05AtanDown ^ 2) 3 3 = q11EdgeS005G030082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge8 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (-4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P05AtanH3 = N3.frac (144264763450006513977042367511781441707195969844319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dcb964147a3123eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P05AtanH4 = N3.frac (13257072938900192350198535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d719d2609073c9bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4567897428969841285489 : Int) * (13257072938900192350198535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-60556949393267846446061561018653891248764558615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH4) = N3.frac (-60556949393267846446061561018653891248764558615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-60556949393267846446061561018653891248764558615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144264763450006513977042367511781441707195969844319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH4)) = N3.frac (144264763450006513977042367511781441707195969844319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144264763450006513977042367511781441707195969844319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144264763450006513977042367511781441707195969844319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH4)) = q11EdgeS005G030082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P05AtanDown ^ 2) 3 2 q11EdgeS005G030082P05AtanH4 q11EdgeS005G030082P05AtanH3 q11EdgeS005G030082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d18c8c92c7dcbff : q11EdgeS005G030082P05AtanH2 = N3.frac (1221130082681149204974154674506317453354374968117196183085038165404966569813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanH2_exact : hsum (-q11EdgeS005G030082P05AtanDown ^ 2) 2 4 = q11EdgeS005G030082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge8 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (-4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P05AtanH2 = N3.frac (1221130082681149204974154674506317453354374968117196183085038165404966569813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d18c8c92c7dcbff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P05AtanH3 = N3.frac (144264763450006513977042367511781441707195969844319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dcb964147a3123eb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4567897428969841285489 : Int) * (144264763450006513977042367511781441707195969844319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-658986642054227085414098701705015622814274483521550978646986418163786991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH3) = N3.frac (-658986642054227085414098701705015622814274483521550978646986418163786991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-658986642054227085414098701705015622814274483521550978646986418163786991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221130082681149204974154674506317453354374968117196183085038165404966569813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH3)) = N3.frac (1221130082681149204974154674506317453354374968117196183085038165404966569813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221130082681149204974154674506317453354374968117196183085038165404966569813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221130082681149204974154674506317453354374968117196183085038165404966569813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH3)) = q11EdgeS005G030082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P05AtanDown ^ 2) 2 3 q11EdgeS005G030082P05AtanH3 q11EdgeS005G030082P05AtanH2 q11EdgeS005G030082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c0522e0a9db9cb07 : q11EdgeS005G030082P05AtanH1 = N3.frac (2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanH1_exact : hsum (-q11EdgeS005G030082P05AtanDown ^ 2) 1 5 = q11EdgeS005G030082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge8 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (-4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P05AtanH1 = N3.frac (2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0522e0a9db9cb07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P05AtanH2 = N3.frac (1221130082681149204974154674506317453354374968117196183085038165404966569813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7d18c8c92c7dcbff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4567897428969841285489 : Int) * (1221130082681149204974154674506317453354374968117196183085038165404966569813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5577996965116951166622460544811529187473284684822846261426467877244782984813764127296510782343557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH2) = N3.frac (-5577996965116951166622460544811529187473284684822846261426467877244782984813764127296510782343557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5577996965116951166622460544811529187473284684822846261426467877244782984813764127296510782343557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH2)) = N3.frac (2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH2)) = q11EdgeS005G030082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P05AtanDown ^ 2) 1 4 q11EdgeS005G030082P05AtanH2 q11EdgeS005G030082P05AtanH1 q11EdgeS005G030082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e60679ad14fbfdd8 : q11EdgeS005G030082P05AtanH0 = N3.frac (8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanH0_exact : hsum (-q11EdgeS005G030082P05AtanDown ^ 2) 0 6 = q11EdgeS005G030082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge8 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (-4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G030082P05AtanH0 = N3.frac (8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e60679ad14fbfdd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G030082P05AtanH1 = N3.frac (2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0522e0a9db9cb07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4567897428969841285489 : Int) * (2461487029523534193999627610081021163178650438637111103027406589157419000291826071149224699629401723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11243820273603163655168556490933929794645600063500528007637123117463841664577663692450306372613785141904757312934311497547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH1) = N3.frac (-11243820273603163655168556490933929794645600063500528007637123117463841664577663692450306372613785141904757312934311497547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11243820273603163655168556490933929794645600063500528007637123117463841664577663692450306372613785141904757312934311497547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH1)) = N3.frac (8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G030082P05AtanDown ^ 2)) * q11EdgeS005G030082P05AtanH1)) = q11EdgeS005G030082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G030082P05AtanDown ^ 2) 0 5 q11EdgeS005G030082P05AtanH1 q11EdgeS005G030082P05AtanH0 q11EdgeS005G030082P05AtanH1_exact hBridge33
theorem q11EdgeS005G030082P05AtanP0_exact : (q11EdgeS005G030082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G030082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G030082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G030082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c8b5455add799bda : q11EdgeS005G030082P05AtanP1 = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanP1_exact : (q11EdgeS005G030082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G030082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G030082P05AtanP1 = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c8b5455add799bda
  have hBridge2 : q11EdgeS005G030082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G030082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge10 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4567897428969841285489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P05AtanP0 * (q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4567897428969841285489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4567897428969841285489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P05AtanP0 * (q11EdgeS005G030082P05AtanDown ^ 2)) = q11EdgeS005G030082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05AtanDown ^ 2) 0 q11EdgeS005G030082P05AtanP0 q11EdgeS005G030082P05AtanP1 q11EdgeS005G030082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_61a620da9d987c92 : q11EdgeS005G030082P05AtanP2 = N3.frac (20865686921589286212047425763622956001969121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanP2_exact : (q11EdgeS005G030082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G030082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G030082P05AtanP2 = N3.frac (20865686921589286212047425763622956001969121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61a620da9d987c92
  have hBridge2 : q11EdgeS005G030082P05AtanP1 = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c8b5455add799bda
  have hBridge3 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge10 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4567897428969841285489 : Int) * (4567897428969841285489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20865686921589286212047425763622956001969121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P05AtanP1 * (q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (20865686921589286212047425763622956001969121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20865686921589286212047425763622956001969121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20865686921589286212047425763622956001969121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P05AtanP1 * (q11EdgeS005G030082P05AtanDown ^ 2)) = q11EdgeS005G030082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05AtanDown ^ 2) 1 q11EdgeS005G030082P05AtanP1 q11EdgeS005G030082P05AtanP2 q11EdgeS005G030082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a55f6f13f12fa555 : q11EdgeS005G030082P05AtanP3 = N3.frac (95312317642817342787012467246456255524377295854180608325923385169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanP3_exact : (q11EdgeS005G030082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G030082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G030082P05AtanP3 = N3.frac (95312317642817342787012467246456255524377295854180608325923385169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a55f6f13f12fa555
  have hBridge2 : q11EdgeS005G030082P05AtanP2 = N3.frac (20865686921589286212047425763622956001969121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_61a620da9d987c92
  have hBridge3 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge10 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20865686921589286212047425763622956001969121 : Int) * (4567897428969841285489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (95312317642817342787012467246456255524377295854180608325923385169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P05AtanP2 * (q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (95312317642817342787012467246456255524377295854180608325923385169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95312317642817342787012467246456255524377295854180608325923385169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (95312317642817342787012467246456255524377295854180608325923385169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P05AtanP2 * (q11EdgeS005G030082P05AtanDown ^ 2)) = q11EdgeS005G030082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05AtanDown ^ 2) 2 q11EdgeS005G030082P05AtanP2 q11EdgeS005G030082P05AtanP3 q11EdgeS005G030082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_05d36ba6997f9014 : q11EdgeS005G030082P05AtanP4 = N3.frac (435376890709782183456234467015201104892486484071474198206925008312117997487229437512641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanP4_exact : (q11EdgeS005G030082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G030082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G030082P05AtanP4 = N3.frac (435376890709782183456234467015201104892486484071474198206925008312117997487229437512641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05d36ba6997f9014
  have hBridge2 : q11EdgeS005G030082P05AtanP3 = N3.frac (95312317642817342787012467246456255524377295854180608325923385169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a55f6f13f12fa555
  have hBridge3 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge10 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95312317642817342787012467246456255524377295854180608325923385169 : Int) * (4567897428969841285489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (435376890709782183456234467015201104892486484071474198206925008312117997487229437512641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P05AtanP3 * (q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (435376890709782183456234467015201104892486484071474198206925008312117997487229437512641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (435376890709782183456234467015201104892486484071474198206925008312117997487229437512641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (435376890709782183456234467015201104892486484071474198206925008312117997487229437512641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P05AtanP3 * (q11EdgeS005G030082P05AtanDown ^ 2)) = q11EdgeS005G030082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05AtanDown ^ 2) 3 q11EdgeS005G030082P05AtanP3 q11EdgeS005G030082P05AtanP4 q11EdgeS005G030082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_00a3e38f631c21fb : q11EdgeS005G030082P05AtanP5 = N3.frac (1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanP5_exact : (q11EdgeS005G030082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G030082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G030082P05AtanP5 = N3.frac (1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_00a3e38f631c21fb
  have hBridge2 : q11EdgeS005G030082P05AtanP4 = N3.frac (435376890709782183456234467015201104892486484071474198206925008312117997487229437512641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_05d36ba6997f9014
  have hBridge3 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge10 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (435376890709782183456234467015201104892486484071474198206925008312117997487229437512641 : Int) * (4567897428969841285489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P05AtanP4 * (q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P05AtanP4 * (q11EdgeS005G030082P05AtanDown ^ 2)) = q11EdgeS005G030082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05AtanDown ^ 2) 4 q11EdgeS005G030082P05AtanP4 q11EdgeS005G030082P05AtanP5 q11EdgeS005G030082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2a671b8c37f36544 : q11EdgeS005G030082P05AtanP6 = N3.frac (9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanP6_exact : (q11EdgeS005G030082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G030082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G030082P05AtanP6 = N3.frac (9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2a671b8c37f36544
  have hBridge2 : q11EdgeS005G030082P05AtanP5 = N3.frac (1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_00a3e38f631c21fb
  have hBridge3 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67586222183 : Int) * (67586222183 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4567897428969841285489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G030082P05AtanDown ^ 2) = (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanDown) := pow_two q11EdgeS005G030082P05AtanDown
  have hBridge10 : (q11EdgeS005G030082P05AtanDown ^ 2) = N3.frac (4567897428969841285489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1988756979706097613608136586874071628402558635587632177007211416202102150837672339279146610925690146127366449 : Int) * (4567897428969841285489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G030082P05AtanP5 * (q11EdgeS005G030082P05AtanDown ^ 2)) = N3.frac (9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G030082P05AtanP5 * (q11EdgeS005G030082P05AtanDown ^ 2)) = q11EdgeS005G030082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G030082P05AtanDown ^ 2) 5 q11EdgeS005G030082P05AtanP5 q11EdgeS005G030082P05AtanP6 q11EdgeS005G030082P05AtanP5_exact hBridge19
def q11EdgeS005G030082P05AtanSeries : QI := ⟨((9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977 : Rat) / (45045 * 2 ^ 520)), ((9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G030082P05AtanShifted : QI := ⟨((7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G030082P05AtanPositive : QI := ⟨((3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901 : Rat) / (859165191650390625 * 2 ^ 520)), ((15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G030082P05AtanValue : QI := ⟨((-1149821598555 : Rat) / 1099511627776), ((-1149821598553 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ac0759209dbb3608 : q11EdgeS005G030082P05AtanSeries.lo = N3.frac (9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5d42f3b8ab36965 : q11EdgeS005G030082P05AtanSeries.hi = N3.frac (9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanSeries_exact : atser q11EdgeS005G030082P05AtanRatio = q11EdgeS005G030082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G030082P05AtanRatio q11EdgeS005G030082P05AtanDown q11EdgeS005G030082P05AtanUp q11EdgeS005G030082P05AtanH0 q11EdgeS005G030082P05AtanP6 q11EdgeS005G030082P05AtanSeries
    q11EdgeS005G030082P05AtanDown_exact q11EdgeS005G030082P05AtanUp_exact q11EdgeS005G030082P05AtanH0_exact q11EdgeS005G030082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P05AtanDown = N3.frac (67586222183) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G030082P05AtanUp = N3.frac (8448277773) (137438953472) := by simp only [q11EdgeS005G030082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G030082P05AtanH0 = N3.frac (8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e60679ad14fbfdd8
  have hBridge7 : q11EdgeS005G030082P05AtanP6 = N3.frac (9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2a671b8c37f36544
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (67586222183 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G030082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (67586222183 : Int) * (8936252007297535099502591374499502214757784972089758943950597547295880168623777075699270842743063800783499733572635753050293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (603967513648490944623223153421182717109520236652596901804756529607154207917150102774872929268726363221898062473561464374586622671249619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanH0) = N3.frac (603967513648490944623223153421182717109520236652596901804756529607154207917150102774872929268726363221898062473561464374586622671249619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67586222183 : Int) * (9084437894445310110840927710048200758191661892373335280676288858980193451717314476292457097777442014371210426375258504020329158561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (613982837941645430693631297181159098082530717955958471464540325322922909424088099102784291497381551468691706915644384586778165259297182558663 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanP6) = N3.frac (613982837941645430693631297181159098082530717955958471464540325322922909424088099102784291497381551468691706915644384586778165259297182558663) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (613982837941645430693631297181159098082530717955958471464540325322922909424088099102784291497381551468691706915644384586778165259297182558663 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (613982837941645430693631297181159098082530717955958471464540325322922909424088099102784291497381551468691706915644384586778165259297182558663 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanP6) / (13 : Rat)) = N3.frac (613982837941645430693631297181159098082530717955958471464540325322922909424088099102784291497381551468691706915644384586778165259297182558663) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((603967513648490944623223153421182717109520236652596901804756529607154207917150102774872929268726363221898062473561464374586622671249619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (613982837941645430693631297181159098082530717955958471464540325322922909424088099102784291497381551468691706915644384586778165259297182558663 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanH0) - ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanP6) / (13 : Rat))) = N3.frac (9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((603967513648490944623223153421182717109520236652596901804756529607154207917150102774872929268726363221898062473561464374586622671249619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (613982837941645430693631297181159098082530717955958471464540325322922909424088099102784291497381551468691706915644384586778165259297182558663 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9491974978955453548926281552264820621523400109452307541213085348402961564785765152397349181172152974662692625920627618797151741575950428376393942893339566077567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanH0) + ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanP6) / (13 : Rat))) = N3.frac (9491974978955453548926281552264820621523400109452307541213085348402961564785765152397349181172152974662692625920627618797151741575950428376393942893339566077567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((8448277773 : Int) * 1099511627776 - (67586222183 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G030082P05AtanUp - q11EdgeS005G030082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9491974978955453548926281552264820621523400109452307541213085348402961564785765152397349181172152974662692625920627618797151741575950428376393942893339566077567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanH0) + ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P05AtanUp - q11EdgeS005G030082P05AtanDown)) = N3.frac (9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G030082P05AtanSeries.lo = N3.frac (9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac0759209dbb3608
  have hBridge52 : q11EdgeS005G030082P05AtanSeries.hi = N3.frac (9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d42f3b8ab36965
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanH0) - ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanP6) / (13 : Rat))) = q11EdgeS005G030082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanH0) + ((q11EdgeS005G030082P05AtanDown * q11EdgeS005G030082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G030082P05AtanUp - q11EdgeS005G030082P05AtanDown)) = q11EdgeS005G030082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_16fe006573436025 : q11EdgeS005G030082P05AtanShifted.lo = N3.frac (7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95c323433ff6bed2 : q11EdgeS005G030082P05AtanShifted.hi = N3.frac (1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanShifted_exact : atanS q11EdgeS005G030082P05AtanReduced = q11EdgeS005G030082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G030082P05AtanReduced q11EdgeS005G030082P05AtanRatio q11EdgeS005G030082P05AtanIndex q11EdgeS005G030082P05AtanSeries q11EdgeS005G030082P05AtanShifted
    q11EdgeS005G030082P05AtanIndex_exact q11EdgeS005G030082P05AtanRatio_exact q11EdgeS005G030082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G030082P05AtanSeries.lo = N3.frac (9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac0759209dbb3608
  have hBridge9 : q11EdgeS005G030082P05AtanSeries.hi = N3.frac (9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5d42f3b8ab36965
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9491974978955449294025214616661985914658510644019757829275209913610754315521310664541586872241626192367552549066475940763622816160365242003708695963864434542977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G030082P05AtanSeries.lo) = N3.frac (7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9491974979096072712375265422327404668739433285694753144549428973893412290032090022372485523530472163075187621761522022909515502904275882440867483704961407055487 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G030082P05AtanSeries.hi) = N3.frac (1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G030082P05AtanShifted.lo = N3.frac (7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16fe006573436025
  have hBridge21 : q11EdgeS005G030082P05AtanShifted.hi = N3.frac (1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95c323433ff6bed2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G030082P05AtanSeries.lo) = q11EdgeS005G030082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G030082P05AtanSeries.hi) = q11EdgeS005G030082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G030082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_28f8691a1c2800a3 : q11EdgeS005G030082P05AtanPositive.lo = N3.frac (3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17766f69e5054c8f : q11EdgeS005G030082P05AtanPositive.hi = N3.frac (15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G030082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G030082P05AtanPositive_exact : atanP q11EdgeS005G030082P05AtanMagnitude = q11EdgeS005G030082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G030082P05AtanMagnitude q11EdgeS005G030082P05AtanReduced q11EdgeS005G030082P05AtanShifted q11EdgeS005G030082P05AtanPositive
    q11EdgeS005G030082P05AtanReduced_exact q11EdgeS005G030082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P05AtanMagnitude = N3.frac (10403919552831817682707) (6026710411162500000000) := by simp only [q11EdgeS005G030082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 6026710411162500000000 < (10403919552831817682707 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G030082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G030082P05AtanShifted.lo = N3.frac (7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16fe006573436025
  have hBridge24 : q11EdgeS005G030082P05AtanShifted.hi = N3.frac (1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95c323433ff6bed2
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1548340740555569881281925812272153583377409733223084282654694581073165058829933159876247893243318307816487911707812835373949180459746838022733391068844099025138894261332126531 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P05AtanShifted.hi) = N3.frac (3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7741703702764438512158314591931207216338247005346692585414531835111486498431104039328519868625485154886962509455178631867727084118914580656431631656111994585649810876497569713 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P05AtanShifted.lo) = N3.frac (15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G030082P05AtanPositive.lo = N3.frac (3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28f8691a1c2800a3
  have hBridge46 : q11EdgeS005G030082P05AtanPositive.hi = N3.frac (15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17766f69e5054c8f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G030082P05AtanShifted.hi) = q11EdgeS005G030082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G030082P05AtanShifted.lo) = q11EdgeS005G030082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G030082P05AtanValue_exact : atanI q11EdgeS005G030082P05AtanArgument = q11EdgeS005G030082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G030082P05AtanArgument q11EdgeS005G030082P05AtanMagnitude q11EdgeS005G030082P05AtanPositive q11EdgeS005G030082P05AtanValue
    q11EdgeS005G030082P05AtanMagnitude_exact q11EdgeS005G030082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P05AtanArgument = N3.frac (-10403919552831817682707) (6026710411162500000000) := by simp only [q11EdgeS005G030082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (6026710411162500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-10403919552831817682707 : Int) * 1 < (0 : Int) * 6026710411162500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G030082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G030082P05AtanPositive.lo = N3.frac (3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28f8691a1c2800a3
  have hBridge10 : q11EdgeS005G030082P05AtanPositive.hi = N3.frac (15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17766f69e5054c8f
  have hBridge11 : (-q11EdgeS005G030082P05AtanPositive.hi) = N3.frac (-15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1149821598555 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5741913027489125749709938730784004543224208931782229550319929222602639151516922636366694006465027172494335464242242032954237666967579619730101632886787140994999910758160007168 rfl
  have hInt14 : (-15419669275696058417888378975900532095858557873532033574379049812043135582474735043118031252503926479262072767197084638921932976684080486449977235983057653322878700618280163407 : Int) * 1099511627776 < ((-1149821598555 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9003074965779045303764474258575915837935655164618755793907556744986395534387933896104996124417008103391833604410352306906781465143361133278616719639557051005000089241839992831 rfl
  have hBridge15 : (rdn (-q11EdgeS005G030082P05AtanPositive.hi)) = N3.frac (-1149821598555) 1099511627776 := root129_rdn_cert (-1149821598555 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G030082P05AtanPositive.lo) = N3.frac (-3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1149821598553 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (-3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1148471856695391311294582839983235510309511793203247990932800151465279749217082391105388254109215478780023403152706928793047658311204002701541747088815607365918827513668173823 rfl
  have hInt19 : (-3083933855136529504712667913300926108008476829563301028922861884261358372007007170645473296296659162480847453491757783508096662632199581058687363326878889803558089685097075901 : Int) * 1099511627776 ≤ (-1149821598553 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1800525741958242899400299757888748565922461026076949077912697042052527187963888915388949772067191576397210410577811939179156168110984147900201923416453231034081172486331826176 rfl
  have hBridge20 : (rup (-q11EdgeS005G030082P05AtanPositive.lo)) = N3.frac (-1149821598553) 1099511627776 := root129_rup_cert (-1149821598553 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G030082P05AtanValue.lo = N3.frac (-1149821598555) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G030082P05AtanValue.hi = N3.frac (-1149821598553) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1149821598555 : Int) * 1099511627776 = (-1149821598555 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G030082P05AtanPositive.hi)) = q11EdgeS005G030082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1149821598553 : Int) * 1099511627776 = (-1149821598553 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G030082P05AtanPositive.lo)) = q11EdgeS005G030082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G030082P05 : EV := ⟨⟨((89783267881 : Rat) / 274877906944), ((179566535763 : Rat) / 549755813888)⟩, ⟨((29344283965 : Rat) / 1099511627776), ((58688567931 : Rat) / 2199023255552)⟩, ⟨((-1149821598555 : Rat) / 1099511627776), ((-1149821598553 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G030082P05AtU_exact : edge q11EdgeS005G030082P05U q11EdgeS005G030082Y = q11EdgeS005G030082P05 := by
  refine q11Edge082_exact q11EdgeS005G030082P05U q11EdgeS005G030082Y q11EdgeS005G030082P05LogArgument q11EdgeS005G030082P05AtanArgument q11EdgeS005G030082P05LogValue q11EdgeS005G030082P05AtanValue q11EdgeS005G030082P05
    q11EdgeS005G030082P05LogArgument_exact q11EdgeS005G030082P05AtanArgument_exact q11EdgeS005G030082P05LogValue_exact q11EdgeS005G030082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G030082P05U = N3.frac (-10403919552831817682707) (11706783605961585722500) := by simp only [q11EdgeS005G030082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (11706783605961585722500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-10403919552831817682707 : Int) * 1 < (0 : Int) * 11706783605961585722500 := by decide +kernel
  have hBridge19 : q11EdgeS005G030082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4682713442384634289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4682713442384634289 ≤ (2410684164465000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G030082P05LogValue.lo = N3.frac (29344283965) (549755813888) := by simp only [q11EdgeS005G030082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G030082P05LogValue.hi = N3.frac (58688567931) (1099511627776) := by simp only [q11EdgeS005G030082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (29344283965 : Int) * (1099511627776 : Int) = (29344283965 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.lo) = N3.frac (29344283965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (58688567931 : Int) * (2199023255552 : Int) = (58688567931 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.hi) = N3.frac (58688567931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G030082P05AtanValue.lo = N3.frac (-1149821598555) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G030082P05AtanValue.hi = N3.frac (-1149821598553) (1099511627776) := by simp only [q11EdgeS005G030082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((58688567931 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2140334687621 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2140334687621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-10403919552831817682707 : Int) * (-2140334687621 : Int) * (25743489397224428190944272056320000 : Int) = (22267869906144302505866310938670047 : Int) * 11706783605961585722500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.hi) - (1 : Rat))) = N3.frac (22267869906144302505866310938670047) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2410684164465000000 : Int) * (-1149821598555 : Int) * (80448404366326338096700850176 : Int) = (-43310261243693294161688671875 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G030082Y * q11EdgeS005G030082P05AtanValue.lo) = N3.frac (-43310261243693294161688671875) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25743489397224428190944272056320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((22267869906144302505866310938670047 : Int) * 80448404366326338096700850176 + (-43310261243693294161688671875 : Int) * 25743489397224428190944272056320000) * (25743489397224428190944272056320000 : Int) = (8408586308162448374125935938670047 : Int) * 25743489397224428190944272056320000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P05AtanValue.lo)) = N3.frac (8408586308162448374125935938670047) (25743489397224428190944272056320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((29344283965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1070167343811 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1070167343811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11706783605961585722500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-10403919552831817682707 : Int) * (-1070167343811 : Int) * (12871744698612214095472136028160000 : Int) = (11133934953077353212709571378176377 : Int) * 11706783605961585722500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.lo) - (1 : Rat))) = N3.frac (11133934953077353212709571378176377) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4682713442384634289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2410684164465000000 : Int) * (-1149821598553 : Int) * (80448404366326338096700850176 : Int) = (-43310261243617960281549140625 : Int) * 4682713442384634289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G030082Y * q11EdgeS005G030082P05AtanValue.hi) = N3.frac (-43310261243617960281549140625) (80448404366326338096700850176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80448404366326338096700850176 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (12871744698612214095472136028160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((11133934953077353212709571378176377 : Int) * 80448404366326338096700850176 + (-43310261243617960281549140625 : Int) * 12871744698612214095472136028160000) * (12871744698612214095472136028160000 : Int) = (4204293154098479567661708878176377 : Int) * 12871744698612214095472136028160000 * 80448404366326338096700850176 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P05AtanValue.hi)) = N3.frac (4204293154098479567661708878176377) (12871744698612214095472136028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25743489397224428190944272056320000 : Nat) := by decide +kernel
  have hInt79 : (359133071524 : Int) * 25743489397224428190944272056320000 ≤ (8408586308162448374125935938670047 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8408586308162448374125935938670047 : Int) * 1099511627776 < ((359133071524 : Int)+1) * 25743489397224428190944272056320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P05AtanValue.lo))) = N3.frac (359133071524) 1099511627776 := root129_rdn_cert (359133071524 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12871744698612214095472136028160000 : Nat) := by decide +kernel
  have hInt83 : ((359133071526 : Int)-1) * 12871744698612214095472136028160000 < (4204293154098479567661708878176377 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4204293154098479567661708878176377 : Int) * 1099511627776 ≤ (359133071526 : Int) * 12871744698612214095472136028160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P05AtanValue.hi))) = N3.frac (359133071526) 1099511627776 := root129_rup_cert (359133071526 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G030082P05.g.lo = N3.frac (89783267881) (274877906944) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (359133071524 : Int) * 274877906944 = (89783267881 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P05AtanValue.lo))) = q11EdgeS005G030082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G030082P05.g.hi = N3.frac (179566535763) (549755813888) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (359133071526 : Int) * 549755813888 = (179566535763 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G030082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G030082Y * q11EdgeS005G030082P05AtanValue.hi))) = q11EdgeS005G030082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G030082P05.l.lo = N3.frac (29344283965) (1099511627776) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (29344283965 : Int) * 1099511627776 = (29344283965 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.lo) = q11EdgeS005G030082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G030082P05.l.hi = N3.frac (58688567931) (2199023255552) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (58688567931 : Int) * 2199023255552 = (58688567931 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G030082P05LogValue.hi) = q11EdgeS005G030082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G030082P05.a.lo = N3.frac (-1149821598555) (1099511627776) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1149821598555 : Int) * 1099511627776 = (-1149821598555 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G030082P05AtanValue.lo = q11EdgeS005G030082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G030082P05.a.hi = N3.frac (-1149821598553) (1099511627776) := by simp only [q11EdgeS005G030082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1149821598553 : Int) * 1099511627776 = (-1149821598553 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G030082P05AtanValue.hi = q11EdgeS005G030082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G030082P05_exact : edge (q11EdgeS005G030082X - pinnedEdge 5) q11EdgeS005G030082Y = q11EdgeS005G030082P05 := by
  rw [q11EdgeS005G030082P05U_exact]
  exact q11EdgeS005G030082P05AtU_exact

end Li2Lean.P0.Q11Data
end
