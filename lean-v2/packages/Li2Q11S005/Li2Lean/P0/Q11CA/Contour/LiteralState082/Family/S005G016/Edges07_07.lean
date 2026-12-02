/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G016.Coordinates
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

def q11EdgeS005G016082P07U : Rat := ((-10822035557836238237 : Rat) / 21016927194037200625)
def q11EdgeS005G016082P07LogArgument : Rat := ((601111721729137423854338905407020868169 : Rat) / 441711228679460399290393976386500390625)
def q11EdgeS005G016082P07AtanArgument : Rat := ((-10822035557836238237 : Rat) / 21999892456875000000)
theorem q11EdgeS005G016082P07U_exact : q11EdgeS005G016082X - pinnedEdge 7 = q11EdgeS005G016082P07U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21016927194037200625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (36 : Int) * 168135417552297605000) * (21016927194037200625 : Int) = (-10822035557836238237 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 7) = N3.frac (-10822035557836238237) (21016927194037200625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P07U = N3.frac (-10822035557836238237) (21016927194037200625) := by simp only [q11EdgeS005G016082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (21016927194037200625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21016927194037200625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10822035557836238237 : Int) * 21016927194037200625 = (-10822035557836238237 : Int) * 21016927194037200625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 7) = q11EdgeS005G016082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P07LogArgument_exact : q11EdgeS005G016082P07U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P07LogArgument := by
  have hBridge1 : q11EdgeS005G016082P07U = N3.frac (-10822035557836238237) (21016927194037200625) := by simp only [q11EdgeS005G016082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (21016927194037200625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (21016927194037200625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10822035557836238237 : Int) * (-10822035557836238237 : Int) * (441711228679460399290393976386500390625 : Int) = (117116453615071900119573280407020868169 : Int) * 21016927194037200625 * 21016927194037200625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P07U * q11EdgeS005G016082P07U) = N3.frac (117116453615071900119573280407020868169) (441711228679460399290393976386500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07U ^ 2) = (q11EdgeS005G016082P07U * q11EdgeS005G016082P07U) := pow_two q11EdgeS005G016082P07U
  have hBridge8 : (q11EdgeS005G016082P07U ^ 2) = N3.frac (117116453615071900119573280407020868169) (441711228679460399290393976386500390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35199827931000000 : Int) * (35199827931000000 : Int) * (1130780745419418622183408579549441 : Int) = (1239027886372007740761000000000000 : Int) * 33627083510459521 * 33627083510459521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G016082Y * q11EdgeS005G016082Y) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G016082Y ^ 2) = (q11EdgeS005G016082Y * q11EdgeS005G016082Y) := pow_two q11EdgeS005G016082Y
  have hBridge16 : (q11EdgeS005G016082Y ^ 2) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := hBridge15.trans hBridge14
  have hInt17 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((117116453615071900119573280407020868169 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 441711228679460399290393976386500390625) * (441711228679460399290393976386500390625 : Int) = (601111721729137423854338905407020868169 : Int) * 441711228679460399290393976386500390625 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P07U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (601111721729137423854338905407020868169) (441711228679460399290393976386500390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P07LogArgument = N3.frac (601111721729137423854338905407020868169) (441711228679460399290393976386500390625) := by simp only [q11EdgeS005G016082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (601111721729137423854338905407020868169 : Int) * 441711228679460399290393976386500390625 = (601111721729137423854338905407020868169 : Int) * 441711228679460399290393976386500390625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P07U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P07AtanArgument_exact : q11EdgeS005G016082P07U / q11EdgeS005G016082Y = q11EdgeS005G016082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P07U = N3.frac (-10822035557836238237) (21016927194037200625) := by simp only [q11EdgeS005G016082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (21016927194037200625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10822035557836238237 : Int) * 33627083510459521 * (21999892456875000000 : Int) = (-10822035557836238237 : Int) * 21016927194037200625 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P07U / q11EdgeS005G016082Y) = N3.frac (-10822035557836238237) (21999892456875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P07AtanArgument = N3.frac (-10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-10822035557836238237 : Int) * 21999892456875000000 = (-10822035557836238237 : Int) * 21999892456875000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P07U / q11EdgeS005G016082Y) = q11EdgeS005G016082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P07LogK : Int := 1
def q11EdgeS005G016082P07LogDown : Rat := ((748146396017 : Rat) / 1099511627776)
def q11EdgeS005G016082P07LogUp : Rat := ((374073198009 : Rat) / 549755813888)
def q11EdgeS005G016082P07LogY : Rat := ((-351365231759 : Rat) / 1847658023793)
theorem q11EdgeS005G016082P07LogK_exact : logRed q11EdgeS005G016082P07LogArgument = q11EdgeS005G016082P07LogK := by
  have hBridge1 : q11EdgeS005G016082P07LogArgument = N3.frac (601111721729137423854338905407020868169) (441711228679460399290393976386500390625) := by simp only [q11EdgeS005G016082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (441711228679460399290393976386500390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-150233106556684611515631243835918315071 : Int) * 601111721729137423854338905407020868169 + (204447782803681592257210374338895242488 : Int) * 441711228679460399290393976386500390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P07LogArgument.num = (601111721729137423854338905407020868169 : Int) ∧ q11EdgeS005G016082P07LogArgument.den = (441711228679460399290393976386500390625 : Nat) := N3.canonical hInt2 (-150233106556684611515631243835918315071) (204447782803681592257210374338895242488) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 601111721729137423854338905407020868169 := by decide +kernel
  have hInt6 : (601111721729137423854338905407020868169 : Nat) < 2 ^ (128 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 601111721729137423854338905407020868169 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 441711228679460399290393976386500390625 := by decide +kernel
  have hInt9 : (441711228679460399290393976386500390625 : Nat) < 2 ^ (128 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 441711228679460399290393976386500390625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (601111721729137423854338905407020868169 : Int) * 1 * (441711228679460399290393976386500390625 : Int) = (601111721729137423854338905407020868169 : Int) * 441711228679460399290393976386500390625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P07LogArgument / pow2z (0 : Int)) = N3.frac (601111721729137423854338905407020868169) (441711228679460399290393976386500390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (441711228679460399290393976386500390625 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 441711228679460399290393976386500390625 < (601111721729137423854338905407020868169 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G016082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (128 : Int) - 128 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601111721729137423854338905407020868169 : Int) - (Nat.log2 441711228679460399290393976386500390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G016082P07LogArgument (0) he hBridge42
theorem q11EdgeS005G016082P07LogDown_exact : rdn (q11EdgeS005G016082P07LogArgument / pow2z q11EdgeS005G016082P07LogK) = q11EdgeS005G016082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogArgument = N3.frac (601111721729137423854338905407020868169) (441711228679460399290393976386500390625) := by simp only [q11EdgeS005G016082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (883422457358920798580787952773000781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (601111721729137423854338905407020868169 : Int) * 1 * (883422457358920798580787952773000781250 : Int) = (601111721729137423854338905407020868169 : Int) * 441711228679460399290393976386500390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P07LogArgument / pow2z q11EdgeS005G016082P07LogK) = N3.frac (601111721729137423854338905407020868169) (883422457358920798580787952773000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (883422457358920798580787952773000781250 : Nat) := by decide +kernel
  have hInt17 : (748146396017 : Int) * 883422457358920798580787952773000781250 ≤ (601111721729137423854338905407020868169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (601111721729137423854338905407020868169 : Int) * 1099511627776 < ((748146396017 : Int)+1) * 883422457358920798580787952773000781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P07LogArgument / pow2z q11EdgeS005G016082P07LogK)) = N3.frac (748146396017) 1099511627776 := root129_rdn_cert (748146396017 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P07LogDown = N3.frac (748146396017) (1099511627776) := by simp only [q11EdgeS005G016082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (748146396017 : Int) * 1099511627776 = (748146396017 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P07LogArgument / pow2z q11EdgeS005G016082P07LogK)) = q11EdgeS005G016082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P07LogUp_exact : rup (q11EdgeS005G016082P07LogArgument / pow2z q11EdgeS005G016082P07LogK) = q11EdgeS005G016082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogArgument = N3.frac (601111721729137423854338905407020868169) (441711228679460399290393976386500390625) := by simp only [q11EdgeS005G016082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (441711228679460399290393976386500390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (883422457358920798580787952773000781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (601111721729137423854338905407020868169 : Int) * 1 * (883422457358920798580787952773000781250 : Int) = (601111721729137423854338905407020868169 : Int) * 441711228679460399290393976386500390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P07LogArgument / pow2z q11EdgeS005G016082P07LogK) = N3.frac (601111721729137423854338905407020868169) (883422457358920798580787952773000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (883422457358920798580787952773000781250 : Nat) := by decide +kernel
  have hInt17 : ((748146396018 : Int)-1) * 883422457358920798580787952773000781250 < (601111721729137423854338905407020868169 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (601111721729137423854338905407020868169 : Int) * 1099511627776 ≤ (748146396018 : Int) * 883422457358920798580787952773000781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P07LogArgument / pow2z q11EdgeS005G016082P07LogK)) = N3.frac (748146396018) 1099511627776 := root129_rup_cert (748146396018 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P07LogUp = N3.frac (374073198009) (549755813888) := by simp only [q11EdgeS005G016082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (748146396018 : Int) * 549755813888 = (374073198009 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P07LogArgument / pow2z q11EdgeS005G016082P07LogK)) = q11EdgeS005G016082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P07LogY_exact : logCoordinate q11EdgeS005G016082P07LogDown = q11EdgeS005G016082P07LogY := by
  have hBridge1 : q11EdgeS005G016082P07LogDown = N3.frac (748146396017) (1099511627776) := by simp only [q11EdgeS005G016082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((748146396017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-351365231759 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P07LogDown - (1 : Rat)) = N3.frac (-351365231759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((748146396017 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1847658023793 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P07LogDown + (1 : Rat)) = N3.frac (1847658023793) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-351365231759 : Int) * 1099511627776 * (1847658023793 : Int) = (-351365231759 : Int) * 1099511627776 * (1847658023793 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P07LogDown - (1 : Rat)) / (q11EdgeS005G016082P07LogDown + (1 : Rat))) = N3.frac (-351365231759) (1847658023793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P07LogDown = ((q11EdgeS005G016082P07LogDown - (1 : Rat)) / (q11EdgeS005G016082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P07LogDown = N3.frac (-351365231759) (1847658023793) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-351365231759 : Int) * 1847658023793 = (-351365231759 : Int) * 1847658023793 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P07LogDown = q11EdgeS005G016082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P07LogH0 : Rat := ((180715669572933690213777684244719184851026111181807903915579651716173644846354913169746862154894024188482847900822641164757388 : Rat) / 178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865)
def q11EdgeS005G016082P07LogH1 : Rat := ((17818861972355497369291977963017215537838295481974473577355413946041570422475038684198748987576463883 : Rat) / 52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385)
def q11EdgeS005G016082P07LogH2 : Rat := ((3144943244702747614442896260673405299738757935937559143580663615528075313248 : Rat) / 15317584459381839096895357484190029819225194811125606192892185003412561048865)
def q11EdgeS005G016082P07LogH3 : Rat := ((131909905221400752991353666441649879767122902943095 : Rat) / 897381463903138115802472524419466071026793970577677)
def q11EdgeS005G016082P07LogH4 : Rat := ((4295928848506077526142452 : Rat) / 37552241901753195695175339)
def q11EdgeS005G016082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P07LogP1 : Rat := ((123457526089055782234081 : Rat) / 3413840172886654154106849)
def q11EdgeS005G016082P07LogP2 : Rat := ((15241760748029889109159718636536057067477914561 : Rat) / 11654304726014780724707435382070987935412908708801)
def q11EdgeS005G016082P07LogP3 : Rat := ((1881710075193046409511716133371921393983546822840305309371339420353441 : Rat) / 39785933660732049602325603855039038491494012496430145955564116891980678049)
def q11EdgeS005G016082P07LogP4 : Rat := ((232311270700184644805567466913005068172044756252591975846371654425207939036920907501615822721 : Rat) / 135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601)
def q11EdgeS005G016082P07LogP5 : Rat := ((28680574763249745924882396135488433502410818506705932095299177056149846034622254660872748342996794550877756220354401 : Rat) / 463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249)
def q11EdgeS005G016082P07LogP6 : Rat := ((3540832807083020372478811073637341623545251255776391116062228462842221104206983017246814584304563080628186478494855222544967552013360540481 : Rat) / 1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401)
theorem q11EdgeS005G016082P07LogH6_exact : hsum (q11EdgeS005G016082P07LogY ^ 2) 6 0 = q11EdgeS005G016082P07LogH6 := by
  have hBridge1 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge8 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P07LogH5_exact : hsum (q11EdgeS005G016082P07LogY ^ 2) 5 1 = q11EdgeS005G016082P07LogH5 := by
  have hBridge1 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge8 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123457526089055782234081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3413840172886654154106849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH6)) = q11EdgeS005G016082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 5 0 q11EdgeS005G016082P07LogH6 q11EdgeS005G016082P07LogH5 q11EdgeS005G016082P07LogH6_exact hBridge32
theorem q11EdgeS005G016082P07LogH4_exact : hsum (q11EdgeS005G016082P07LogY ^ 2) 4 2 = q11EdgeS005G016082P07LogH4 := by
  have hBridge1 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge8 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogH4 = N3.frac (4295928848506077526142452) (37552241901753195695175339) := by simp only [q11EdgeS005G016082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37552241901753195695175339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123457526089055782234081 : Int) * (1 : Int) * (37552241901753195695175339 : Int) = (123457526089055782234081 : Int) * 3413840172886654154106849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH5) = N3.frac (123457526089055782234081) (37552241901753195695175339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37552241901753195695175339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37552241901753195695175339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37552241901753195695175339 + (123457526089055782234081 : Int) * 9) * (37552241901753195695175339 : Int) = (4295928848506077526142452 : Int) * 9 * 37552241901753195695175339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH5)) = N3.frac (4295928848506077526142452) (37552241901753195695175339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37552241901753195695175339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37552241901753195695175339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4295928848506077526142452 : Int) * 37552241901753195695175339 = (4295928848506077526142452 : Int) * 37552241901753195695175339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH5)) = q11EdgeS005G016082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 4 1 q11EdgeS005G016082P07LogH5 q11EdgeS005G016082P07LogH4 q11EdgeS005G016082P07LogH5_exact hBridge32
theorem q11EdgeS005G016082P07LogH3_exact : hsum (q11EdgeS005G016082P07LogY ^ 2) 3 3 = q11EdgeS005G016082P07LogH3 := by
  have hBridge1 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge8 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogH3 = N3.frac (131909905221400752991353666441649879767122902943095) (897381463903138115802472524419466071026793970577677) := by simp only [q11EdgeS005G016082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P07LogH4 = N3.frac (4295928848506077526142452) (37552241901753195695175339) := by simp only [q11EdgeS005G016082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37552241901753195695175339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (128197351986162587971781789202780867289541995796811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123457526089055782234081 : Int) * (4295928848506077526142452 : Int) * (128197351986162587971781789202780867289541995796811 : Int) = (530364747891166431367411034124144639654415306612 : Int) * 3413840172886654154106849 * 37552241901753195695175339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH4) = N3.frac (530364747891166431367411034124144639654415306612) (128197351986162587971781789202780867289541995796811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128197351986162587971781789202780867289541995796811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (897381463903138115802472524419466071026793970577677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 128197351986162587971781789202780867289541995796811 + (530364747891166431367411034124144639654415306612 : Int) * 7) * (897381463903138115802472524419466071026793970577677 : Int) = (131909905221400752991353666441649879767122902943095 : Int) * 7 * 128197351986162587971781789202780867289541995796811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH4)) = N3.frac (131909905221400752991353666441649879767122902943095) (897381463903138115802472524419466071026793970577677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (897381463903138115802472524419466071026793970577677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (897381463903138115802472524419466071026793970577677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (131909905221400752991353666441649879767122902943095 : Int) * 897381463903138115802472524419466071026793970577677 = (131909905221400752991353666441649879767122902943095 : Int) * 897381463903138115802472524419466071026793970577677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH4)) = q11EdgeS005G016082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 3 2 q11EdgeS005G016082P07LogH4 q11EdgeS005G016082P07LogH3 q11EdgeS005G016082P07LogH4_exact hBridge32
theorem q11EdgeS005G016082P07LogH2_exact : hsum (q11EdgeS005G016082P07LogY ^ 2) 2 4 = q11EdgeS005G016082P07LogH2 := by
  have hBridge1 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge8 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogH2 = N3.frac (3144943244702747614442896260673405299738757935937559143580663615528075313248) (15317584459381839096895357484190029819225194811125606192892185003412561048865) := by simp only [q11EdgeS005G016082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P07LogH3 = N3.frac (131909905221400752991353666441649879767122902943095) (897381463903138115802472524419466071026793970577677) := by simp only [q11EdgeS005G016082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (897381463903138115802472524419466071026793970577677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3063516891876367819379071496838005963845038962225121238578437000682512209773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123457526089055782234081 : Int) * (131909905221400752991353666441649879767122902943095 : Int) * (3063516891876367819379071496838005963845038962225121238578437000682512209773 : Int) = (16285270565275959012764952767079867178743794742487581000445322969112620695 : Int) * 3413840172886654154106849 * 897381463903138115802472524419466071026793970577677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH3) = N3.frac (16285270565275959012764952767079867178743794742487581000445322969112620695) (3063516891876367819379071496838005963845038962225121238578437000682512209773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3063516891876367819379071496838005963845038962225121238578437000682512209773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15317584459381839096895357484190029819225194811125606192892185003412561048865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3063516891876367819379071496838005963845038962225121238578437000682512209773 + (16285270565275959012764952767079867178743794742487581000445322969112620695 : Int) * 5) * (15317584459381839096895357484190029819225194811125606192892185003412561048865 : Int) = (3144943244702747614442896260673405299738757935937559143580663615528075313248 : Int) * 5 * 3063516891876367819379071496838005963845038962225121238578437000682512209773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH3)) = N3.frac (3144943244702747614442896260673405299738757935937559143580663615528075313248) (15317584459381839096895357484190029819225194811125606192892185003412561048865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15317584459381839096895357484190029819225194811125606192892185003412561048865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15317584459381839096895357484190029819225194811125606192892185003412561048865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3144943244702747614442896260673405299738757935937559143580663615528075313248 : Int) * 15317584459381839096895357484190029819225194811125606192892185003412561048865 = (3144943244702747614442896260673405299738757935937559143580663615528075313248 : Int) * 15317584459381839096895357484190029819225194811125606192892185003412561048865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH3)) = q11EdgeS005G016082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 2 3 q11EdgeS005G016082P07LogH3 q11EdgeS005G016082P07LogH2 q11EdgeS005G016082P07LogH3_exact hBridge32
theorem q11EdgeS005G016082P07LogH1_exact : hsum (q11EdgeS005G016082P07LogY ^ 2) 1 5 = q11EdgeS005G016082P07LogH1 := by
  have hBridge1 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge8 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogH1 = N3.frac (17818861972355497369291977963017215537838295481974473577355413946041570422475038684198748987576463883) (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385) := by simp only [q11EdgeS005G016082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P07LogH2 = N3.frac (3144943244702747614442896260673405299738757935937559143580663615528075313248) (15317584459381839096895357484190029819225194811125606192892185003412561048865) := by simp only [q11EdgeS005G016082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15317584459381839096895357484190029819225194811125606192892185003412561048865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123457526089055782234081 : Int) * (3144943244702747614442896260673405299738757935937559143580663615528075313248 : Int) * (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 : Int) = (388266912681489206620313846633500197476589056249588412006920940516337421963578514210622997336405088 : Int) * 3413840172886654154106849 * 15317584459381839096895357484190029819225194811125606192892185003412561048865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH2) = N3.frac (388266912681489206620313846633500197476589056249588412006920940516337421963578514210622997336405088) (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 + (388266912681489206620313846633500197476589056249588412006920940516337421963578514210622997336405088 : Int) * 3) * (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 : Int) = (17818861972355497369291977963017215537838295481974473577355413946041570422475038684198748987576463883 : Int) * 3 * 52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH2)) = N3.frac (17818861972355497369291977963017215537838295481974473577355413946041570422475038684198748987576463883) (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17818861972355497369291977963017215537838295481974473577355413946041570422475038684198748987576463883 : Int) * 52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 = (17818861972355497369291977963017215537838295481974473577355413946041570422475038684198748987576463883 : Int) * 52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH2)) = q11EdgeS005G016082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 1 4 q11EdgeS005G016082P07LogH2 q11EdgeS005G016082P07LogH1 q11EdgeS005G016082P07LogH2_exact hBridge32
theorem q11EdgeS005G016082P07LogH0_exact : hsum (q11EdgeS005G016082P07LogY ^ 2) 0 6 = q11EdgeS005G016082P07LogH0 := by
  have hBridge1 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge8 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P07LogH0 = N3.frac (180715669572933690213777684244719184851026111181807903915579651716173644846354913169746862154894024188482847900822641164757388) (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865) := by simp only [q11EdgeS005G016082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P07LogH1 = N3.frac (17818861972355497369291977963017215537838295481974473577355413946041570422475038684198748987576463883) (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385) := by simp only [q11EdgeS005G016082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (123457526089055782234081 : Int) * (17818861972355497369291977963017215537838295481974473577355413946041570422475038684198748987576463883 : Int) * (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 : Int) = (2199872616829362789181534200532811989234776051007318927019698721669980407872913583090414633866145131569791095656207748196523 : Int) * 3413840172886654154106849 * 52291785179022024488014992349151146021085119277174655496045479016575699001534380509964377970720176385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH1) = N3.frac (2199872616829362789181534200532811989234776051007318927019698721669980407872913583090414633866145131569791095656207748196523) (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 + (2199872616829362789181534200532811989234776051007318927019698721669980407872913583090414633866145131569791095656207748196523 : Int) * 1) * (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 : Int) = (180715669572933690213777684244719184851026111181807903915579651716173644846354913169746862154894024188482847900822641164757388 : Int) * 1 * 178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH1)) = N3.frac (180715669572933690213777684244719184851026111181807903915579651716173644846354913169746862154894024188482847900822641164757388) (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (180715669572933690213777684244719184851026111181807903915579651716173644846354913169746862154894024188482847900822641164757388 : Int) * 178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 = (180715669572933690213777684244719184851026111181807903915579651716173644846354913169746862154894024188482847900822641164757388 : Int) * 178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P07LogY ^ 2) * q11EdgeS005G016082P07LogH1)) = q11EdgeS005G016082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 0 5 q11EdgeS005G016082P07LogH1 q11EdgeS005G016082P07LogH0 q11EdgeS005G016082P07LogH1_exact hBridge32
theorem q11EdgeS005G016082P07LogP0_exact : (q11EdgeS005G016082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P07LogP0 := by
  have hBridge1 : q11EdgeS005G016082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P07LogP1_exact : (q11EdgeS005G016082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P07LogP1 := by
  have hBridge1 : q11EdgeS005G016082P07LogP1 = N3.frac (123457526089055782234081) (3413840172886654154106849) := by simp only [q11EdgeS005G016082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge10 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (123457526089055782234081 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1 * 3413840172886654154106849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P07LogP0 * (q11EdgeS005G016082P07LogY ^ 2)) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (123457526089055782234081 : Int) * 3413840172886654154106849 = (123457526089055782234081 : Int) * 3413840172886654154106849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P07LogP0 * (q11EdgeS005G016082P07LogY ^ 2)) = q11EdgeS005G016082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 0 q11EdgeS005G016082P07LogP0 q11EdgeS005G016082P07LogP1 q11EdgeS005G016082P07LogP0_exact hBridge19
theorem q11EdgeS005G016082P07LogP2_exact : (q11EdgeS005G016082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P07LogP2 := by
  have hBridge1 : q11EdgeS005G016082P07LogP2 = N3.frac (15241760748029889109159718636536057067477914561) (11654304726014780724707435382070987935412908708801) := by simp only [q11EdgeS005G016082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P07LogP1 = N3.frac (123457526089055782234081) (3413840172886654154106849) := by simp only [q11EdgeS005G016082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge10 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge9.trans hBridge8
  have hInt11 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11654304726014780724707435382070987935412908708801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123457526089055782234081 : Int) * (123457526089055782234081 : Int) * (11654304726014780724707435382070987935412908708801 : Int) = (15241760748029889109159718636536057067477914561 : Int) * 3413840172886654154106849 * 3413840172886654154106849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P07LogP1 * (q11EdgeS005G016082P07LogY ^ 2)) = N3.frac (15241760748029889109159718636536057067477914561) (11654304726014780724707435382070987935412908708801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11654304726014780724707435382070987935412908708801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11654304726014780724707435382070987935412908708801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15241760748029889109159718636536057067477914561 : Int) * 11654304726014780724707435382070987935412908708801 = (15241760748029889109159718636536057067477914561 : Int) * 11654304726014780724707435382070987935412908708801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P07LogP1 * (q11EdgeS005G016082P07LogY ^ 2)) = q11EdgeS005G016082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 1 q11EdgeS005G016082P07LogP1 q11EdgeS005G016082P07LogP2 q11EdgeS005G016082P07LogP1_exact hBridge19
theorem q11EdgeS005G016082P07LogP3_exact : (q11EdgeS005G016082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P07LogP3 := by
  have hBridge1 : q11EdgeS005G016082P07LogP3 = N3.frac (1881710075193046409511716133371921393983546822840305309371339420353441) (39785933660732049602325603855039038491494012496430145955564116891980678049) := by simp only [q11EdgeS005G016082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P07LogP2 = N3.frac (15241760748029889109159718636536057067477914561) (11654304726014780724707435382070987935412908708801) := by simp only [q11EdgeS005G016082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge10 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge9.trans hBridge8
  have hInt11 : (11654304726014780724707435382070987935412908708801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39785933660732049602325603855039038491494012496430145955564116891980678049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15241760748029889109159718636536057067477914561 : Int) * (123457526089055782234081 : Int) * (39785933660732049602325603855039038491494012496430145955564116891980678049 : Int) = (1881710075193046409511716133371921393983546822840305309371339420353441 : Int) * 11654304726014780724707435382070987935412908708801 * 3413840172886654154106849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P07LogP2 * (q11EdgeS005G016082P07LogY ^ 2)) = N3.frac (1881710075193046409511716133371921393983546822840305309371339420353441) (39785933660732049602325603855039038491494012496430145955564116891980678049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39785933660732049602325603855039038491494012496430145955564116891980678049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39785933660732049602325603855039038491494012496430145955564116891980678049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1881710075193046409511716133371921393983546822840305309371339420353441 : Int) * 39785933660732049602325603855039038491494012496430145955564116891980678049 = (1881710075193046409511716133371921393983546822840305309371339420353441 : Int) * 39785933660732049602325603855039038491494012496430145955564116891980678049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P07LogP2 * (q11EdgeS005G016082P07LogY ^ 2)) = q11EdgeS005G016082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 2 q11EdgeS005G016082P07LogP2 q11EdgeS005G016082P07LogP3 q11EdgeS005G016082P07LogP2_exact hBridge19
theorem q11EdgeS005G016082P07LogP4_exact : (q11EdgeS005G016082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P07LogP4 := by
  have hBridge1 : q11EdgeS005G016082P07LogP4 = N3.frac (232311270700184644805567466913005068172044756252591975846371654425207939036920907501615822721) (135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601) := by simp only [q11EdgeS005G016082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P07LogP3 = N3.frac (1881710075193046409511716133371921393983546822840305309371339420353441) (39785933660732049602325603855039038491494012496430145955564116891980678049) := by simp only [q11EdgeS005G016082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge10 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge9.trans hBridge8
  have hInt11 : (39785933660732049602325603855039038491494012496430145955564116891980678049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1881710075193046409511716133371921393983546822840305309371339420353441 : Int) * (123457526089055782234081 : Int) * (135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601 : Int) = (232311270700184644805567466913005068172044756252591975846371654425207939036920907501615822721 : Int) * 39785933660732049602325603855039038491494012496430145955564116891980678049 * 3413840172886654154106849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P07LogP3 * (q11EdgeS005G016082P07LogY ^ 2)) = N3.frac (232311270700184644805567466913005068172044756252591975846371654425207939036920907501615822721) (135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (232311270700184644805567466913005068172044756252591975846371654425207939036920907501615822721 : Int) * 135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601 = (232311270700184644805567466913005068172044756252591975846371654425207939036920907501615822721 : Int) * 135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P07LogP3 * (q11EdgeS005G016082P07LogY ^ 2)) = q11EdgeS005G016082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 3 q11EdgeS005G016082P07LogP3 q11EdgeS005G016082P07LogP4 q11EdgeS005G016082P07LogP3_exact hBridge19
theorem q11EdgeS005G016082P07LogP5_exact : (q11EdgeS005G016082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P07LogP5 := by
  have hBridge1 : q11EdgeS005G016082P07LogP5 = N3.frac (28680574763249745924882396135488433502410818506705932095299177056149846034622254660872748342996794550877756220354401) (463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249) := by simp only [q11EdgeS005G016082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P07LogP4 = N3.frac (232311270700184644805567466913005068172044756252591975846371654425207939036920907501615822721) (135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601) := by simp only [q11EdgeS005G016082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge10 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge9.trans hBridge8
  have hInt11 : (135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (232311270700184644805567466913005068172044756252591975846371654425207939036920907501615822721 : Int) * (123457526089055782234081 : Int) * (463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249 : Int) = (28680574763249745924882396135488433502410818506705932095299177056149846034622254660872748342996794550877756220354401 : Int) * 135822818646810453215623356751041937717104205914739364924793451991105711692297092233673709014857601 * 3413840172886654154106849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P07LogP4 * (q11EdgeS005G016082P07LogY ^ 2)) = N3.frac (28680574763249745924882396135488433502410818506705932095299177056149846034622254660872748342996794550877756220354401) (463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28680574763249745924882396135488433502410818506705932095299177056149846034622254660872748342996794550877756220354401 : Int) * 463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249 = (28680574763249745924882396135488433502410818506705932095299177056149846034622254660872748342996794550877756220354401 : Int) * 463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P07LogP4 * (q11EdgeS005G016082P07LogY ^ 2)) = q11EdgeS005G016082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 4 q11EdgeS005G016082P07LogP4 q11EdgeS005G016082P07LogP5 q11EdgeS005G016082P07LogP4_exact hBridge19
theorem q11EdgeS005G016082P07LogP6_exact : (q11EdgeS005G016082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P07LogP6 := by
  have hBridge1 : q11EdgeS005G016082P07LogP6 = N3.frac (3540832807083020372478811073637341623545251255776391116062228462842221104206983017246814584304563080628186478494855222544967552013360540481) (1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401) := by simp only [q11EdgeS005G016082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P07LogP5 = N3.frac (28680574763249745924882396135488433502410818506705932095299177056149846034622254660872748342996794550877756220354401) (463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249) := by simp only [q11EdgeS005G016082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge10 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge9.trans hBridge8
  have hInt11 : (463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28680574763249745924882396135488433502410818506705932095299177056149846034622254660872748342996794550877756220354401 : Int) * (123457526089055782234081 : Int) * (1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401 : Int) = (3540832807083020372478811073637341623545251255776391116062228462842221104206983017246814584304563080628186478494855222544967552013360540481 : Int) * 463677394691180071232717272842042526913743727612469051918337540245464063476576622303003759794877607940033913779653073809249 * 3413840172886654154106849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P07LogP5 * (q11EdgeS005G016082P07LogY ^ 2)) = N3.frac (3540832807083020372478811073637341623545251255776391116062228462842221104206983017246814584304563080628186478494855222544967552013360540481) (1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3540832807083020372478811073637341623545251255776391116062228462842221104206983017246814584304563080628186478494855222544967552013360540481 : Int) * 1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401 = (3540832807083020372478811073637341623545251255776391116062228462842221104206983017246814584304563080628186478494855222544967552013360540481 : Int) * 1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P07LogP5 * (q11EdgeS005G016082P07LogY ^ 2)) = q11EdgeS005G016082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07LogY ^ 2) 5 q11EdgeS005G016082P07LogP5 q11EdgeS005G016082P07LogP6 q11EdgeS005G016082P07LogP5_exact hBridge19
def q11EdgeS005G016082P07LogPositive : QI := ⟨((338786437257 : Rat) / 1099511627776), ((10587076225 : Rat) / 34359738368)⟩
theorem q11EdgeS005G016082P07LogPositive_exact : logPos q11EdgeS005G016082P07LogArgument q11EdgeS005G016082P07LogK = q11EdgeS005G016082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P07LogArgument q11EdgeS005G016082P07LogK q11EdgeS005G016082P07LogDown q11EdgeS005G016082P07LogUp q11EdgeS005G016082P07LogY q11EdgeS005G016082P07LogH0 q11EdgeS005G016082P07LogP6 q11EdgeS005G016082P07LogPositive
    q11EdgeS005G016082P07LogDown_exact q11EdgeS005G016082P07LogUp_exact q11EdgeS005G016082P07LogY_exact q11EdgeS005G016082P07LogH0_exact q11EdgeS005G016082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P07LogDown = N3.frac (748146396017) (1099511627776) := by simp only [q11EdgeS005G016082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P07LogUp = N3.frac (374073198009) (549755813888) := by simp only [q11EdgeS005G016082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P07LogY = N3.frac (-351365231759) (1847658023793) := by simp only [q11EdgeS005G016082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P07LogH0 = N3.frac (180715669572933690213777684244719184851026111181807903915579651716173644846354913169746862154894024188482847900822641164757388) (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865) := by simp only [q11EdgeS005G016082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P07LogP6 = N3.frac (3540832807083020372478811073637341623545251255776391116062228462842221104206983017246814584304563080628186478494855222544967552013360540481) (1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401) := by simp only [q11EdgeS005G016082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (748146396017 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1847658023793 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-351365231759 : Int) * 1 < (0 : Int) * 1847658023793 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G016082P07LogY) = N3.frac (351365231759) (1847658023793) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-351365231759) (1847658023793))
  have hInt18 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-351365231759 : Int) * (180715669572933690213777684244719184851026111181807903915579651716173644846354913169746862154894024188482847900822641164757388 : Int) * (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 : Int) = (-63497203121976710615503106279548079257054351444356435543915647896077854810127250012256427528417364965070427751268893959609473337627485492 : Int) * 1847658023793 * 178515796956104327424596150044186372861791335130800584988559952994503664438481999586656447521027879056913056805166433416560865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0) = N3.frac (-63497203121976710615503106279548079257054351444356435543915647896077854810127250012256427528417364965070427751268893959609473337627485492) (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-63497203121976710615503106279548079257054351444356435543915647896077854810127250012256427528417364965070427751268893959609473337627485492 : Int) * (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 : Int) = (-126994406243953421231006212559096158514108702888712871087831295792155709620254500024512855056834729930140855502537787919218946675254970984 : Int) * 1 * 329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) = N3.frac (-126994406243953421231006212559096158514108702888712871087831295792155709620254500024512855056834729930140855502537787919218946675254970984) (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2924695794734931279749956329771182274591977850343309905084090953180953936924433427529982822001931666753798495348030972395501233019399216771157444891314949218993 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (351365231759 : Int) * (3540832807083020372478811073637341623545251255776391116062228462842221104206983017246814584304563080628186478494855222544967552013360540481 : Int) * (2924695794734931279749956329771182274591977850343309905084090953180953936924433427529982822001931666753798495348030972395501233019399216771157444891314949218993 : Int) = (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079 : Int) * 1847658023793 * 1582920517256171549428447610012311959014622516455099575282821148977132315239900593630979325037447723625154009635301349677687223576109380753790446401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) = N3.frac (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079) (2924695794734931279749956329771182274591977850343309905084090953180953936924433427529982822001931666753798495348030972395501233019399216771157444891314949218993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1847658023793 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-351365231759 : Int) * (-351365231759 : Int) * (3413840172886654154106849 : Int) = (123457526089055782234081 : Int) * 1847658023793 * 1847658023793 := by decide +kernel
  have hBridge37 : (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) = N3.frac (123457526089055782234081) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G016082P07LogY ^ 2) = (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogY) := pow_two q11EdgeS005G016082P07LogY
  have hBridge39 : (q11EdgeS005G016082P07LogY ^ 2) = N3.frac (123457526089055782234081) (3413840172886654154106849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3413840172886654154106849 - (123457526089055782234081 : Int) * 1) * (3413840172886654154106849 : Int) = (3290382646797598371872768 : Int) * 1 * 3413840172886654154106849 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2)) = N3.frac (3290382646797598371872768) (3413840172886654154106849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2924695794734931279749956329771182274591977850343309905084090953180953936924433427529982822001931666753798495348030972395501233019399216771157444891314949218993 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3413840172886654154106849 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2818927601411538720705388467176657932583836224326472195321100813879538050388257841330988031599523667360309498182473535289734346941106223547675741961829771902976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3290382646797598371872768 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079 : Int) * 3413840172886654154106849 * (2818927601411538720705388467176657932583836224326472195321100813879538050388257841330988031599523667360309498182473535289734346941106223547675741961829771902976 : Int) = (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079 : Int) * 2924695794734931279749956329771182274591977850343309905084090953180953936924433427529982822001931666753798495348030972395501233019399216771157444891314949218993 * (3290382646797598371872768 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))) = N3.frac (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079) (2818927601411538720705388467176657932583836224326472195321100813879538050388257841330988031599523667360309498182473535289734346941106223547675741961829771902976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2818927601411538720705388467176657932583836224326472195321100813879538050388257841330988031599523667360309498182473535289734346941106223547675741961829771902976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079 : Int) * (1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488 : Int) = (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079 : Int) * 1 * 2818927601411538720705388467176657932583836224326472195321100813879538050388257841330988031599523667360309498182473535289734346941106223547675741961829771902976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2)))) = N3.frac (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079) (1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G016082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G016082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G016082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((374073198009 : Int) * 1099511627776 - (748146396017 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G016082P07LogUp - q11EdgeS005G016082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (748146396017 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (748146396017 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (748146396017 : Int) = (1 : Int) * 1099511627776 * (748146396017 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P07LogUp - q11EdgeS005G016082P07LogDown) / q11EdgeS005G016082P07LogDown) = N3.frac (1) (748146396017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (542643563271721203735787279931506652022388473182845897599311906671811074699739634456215196082908305966859578400126155543273861786162948032927580327652231091322880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-126994406243953421231006212559096158514108702888712871087831295792155709620254500024512855056834729930140855502537787919218946675254970984 : Int) * 1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488 - (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079 : Int) * 329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945) * (542643563271721203735787279931506652022388473182845897599311906671811074699739634456215196082908305966859578400126155543273861786162948032927580327652231091322880 : Int) = (-208930095751722788508007921245492023303586704313638806562875240070378607147600660140780801478896844595447905392417116974655812882190540448332713738834644329272271 : Int) * 329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 * 1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) = N3.frac (-208930095751722788508007921245492023303586704313638806562875240070378607147600660140780801478896844595447905392417116974655812882190540448332713738834644329272271) (542643563271721203735787279931506652022388473182845897599311906671811074699739634456215196082908305966859578400126155543273861786162948032927580327652231091322880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G016082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (542643563271721203735787279931506652022388473182845897599311906671811074699739634456215196082908305966859578400126155543273861786162948032927580327652231091322880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (51750522925541038869456031792784371568907592123303022155696097056561572523092235036489028557101088139234502639782538942649255922905249408047445328488562688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-208930095751722788508007921245492023303586704313638806562875240070378607147600660140780801478896844595447905392417116974655812882190540448332713738834644329272271 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 542643563271721203735787279931506652022388473182845897599311906671811074699739634456215196082908305966859578400126155543273861786162948032927580327652231091322880) * (51750522925541038869456031792784371568907592123303022155696097056561572523092235036489028557101088139234502639782538942649255922905249408047445328488562688000000000000000000000 : Int) = (15945602434069924883555015868272543952399582821962977806129401295422194274991292296532497896579931868881168613574193321176017988215563037128361695764494051294980671031911623521 : Int) * 542643563271721203735787279931506652022388473182845897599311906671811074699739634456215196082908305966859578400126155543273861786162948032927580327652231091322880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) + ((q11EdgeS005G016082P07LogK : Rat) * L2.lo)) = N3.frac (15945602434069924883555015868272543952399582821962977806129401295422194274991292296532497896579931868881168613574193321176017988215563037128361695764494051294980671031911623521) (51750522925541038869456031792784371568907592123303022155696097056561572523092235036489028557101088139234502639782538942649255922905249408047445328488562688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-126994406243953421231006212559096158514108702888712871087831295792155709620254500024512855056834729930140855502537787919218946675254970984 : Int) * 1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488 + (1244125539880595989929735958205360154673634538709757451975833571312563338130007477761104100518674050666157745324214874758664045712309313370532066336079 : Int) * 329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945) * (180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960 : Int) = (-69643364931248707599983002999865111828486461738313403918787334016328919078975629926891681200948895732022962126491884358336786439339741749951514147841651083497147 : Int) * 329836144619748166377264735811757503310398024185705984025931024262725613227302462377084694679124184830354191111652562598900964984402660945 * 1409463800705769360352694233588328966291918112163236097660550406939769025194128920665494015799761833680154749091236767644867173470553111773837870980914885951488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) = N3.frac (-69643364931248707599983002999865111828486461738313403918787334016328919078975629926891681200948895732022962126491884358336786439339741749951514147841651083497147) (180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (748146396017 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-69643364931248707599983002999865111828486461738313403918787334016328919078975629926891681200948895732022962126491884358336786439339741749951514147841651083497147 : Int) * 748146396017 + (1 : Int) * 180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960) * (180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960 : Int) = (-69643364931006935149136190032552673413425883009523938958681414147390188896121624334037015116219748138044255594179303142947588505963422191952435649050542568558267 : Int) * 180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960 * 748146396017 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) + ((q11EdgeS005G016082P07LogUp - q11EdgeS005G016082P07LogDown) / q11EdgeS005G016082P07LogDown)) = N3.frac (-69643364931006935149136190032552673413425883009523938958681414147390188896121624334037015116219748138044255594179303142947588505963422191952435649050542568558267) (180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G016082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (17250174308513679623152010597594790522969197374434340718565365685520524174364078345496342852367029379744834213260846314216418640968416469349148442829520896000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-69643364931006935149136190032552673413425883009523938958681414147390188896121624334037015116219748138044255594179303142947588505963422191952435649050542568558267 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960) * (17250174308513679623152010597594790522969197374434340718565365685520524174364078345496342852367029379744834213260846314216418640968416469349148442829520896000000000000000000000 : Int) = (5315200841832956905623367242876791468981370675920645729676971976880299701619713851821587001450199324582759742973132108409708319435489091880091685881572746115915110950699801653 : Int) * 180881187757240401245262426643835550674129491060948632533103968890603691566579878152071732027636101988953192800042051847757953928720982677642526775884077030440960 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) + ((q11EdgeS005G016082P07LogUp - q11EdgeS005G016082P07LogDown) / q11EdgeS005G016082P07LogDown)) + ((q11EdgeS005G016082P07LogK : Rat) * L2.hi)) = N3.frac (5315200841832956905623367242876791468981370675920645729676971976880299701619713851821587001450199324582759742973132108409708319435489091880091685881572746115915110950699801653) (17250174308513679623152010597594790522969197374434340718565365685520524174364078345496342852367029379744834213260846314216418640968416469349148442829520896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51750522925541038869456031792784371568907592123303022155696097056561572523092235036489028557101088139234502639782538942649255922905249408047445328488562688000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (338786437257 : Int) * 51750522925541038869456031792784371568907592123303022155696097056561572523092235036489028557101088139234502639782538942649255922905249408047445328488562688000000000000000000000 ≤ (15945602434069924883555015868272543952399582821962977806129401295422194274991292296532497896579931868881168613574193321176017988215563037128361695764494051294980671031911623521 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (15945602434069924883555015868272543952399582821962977806129401295422194274991292296532497896579931868881168613574193321176017988215563037128361695764494051294980671031911623521 : Int) * 1099511627776 < ((338786437257 : Int)+1) * 51750522925541038869456031792784371568907592123303022155696097056561572523092235036489028557101088139234502639782538942649255922905249408047445328488562688000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) + ((q11EdgeS005G016082P07LogK : Rat) * L2.lo))) = N3.frac (338786437257) 1099511627776 := root129_rdn_cert (338786437257 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17250174308513679623152010597594790522969197374434340718565365685520524174364078345496342852367029379744834213260846314216418640968416469349148442829520896000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((338786439200 : Int)-1) * 17250174308513679623152010597594790522969197374434340718565365685520524174364078345496342852367029379744834213260846314216418640968416469349148442829520896000000000000000000000 < (5315200841832956905623367242876791468981370675920645729676971976880299701619713851821587001450199324582759742973132108409708319435489091880091685881572746115915110950699801653 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (5315200841832956905623367242876791468981370675920645729676971976880299701619713851821587001450199324582759742973132108409708319435489091880091685881572746115915110950699801653 : Int) * 1099511627776 ≤ (338786439200 : Int) * 17250174308513679623152010597594790522969197374434340718565365685520524174364078345496342852367029379744834213260846314216418640968416469349148442829520896000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) + ((q11EdgeS005G016082P07LogUp - q11EdgeS005G016082P07LogDown) / q11EdgeS005G016082P07LogDown)) + ((q11EdgeS005G016082P07LogK : Rat) * L2.hi))) = N3.frac (338786439200) 1099511627776 := root129_rup_cert (338786439200 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G016082P07LogPositive.lo = N3.frac (338786437257) (1099511627776) := by simp only [q11EdgeS005G016082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G016082P07LogPositive.hi = N3.frac (10587076225) (34359738368) := by simp only [q11EdgeS005G016082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (338786437257 : Int) * 1099511627776 = (338786437257 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) + ((q11EdgeS005G016082P07LogK : Rat) * L2.lo))) = q11EdgeS005G016082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (338786439200 : Int) * 34359738368 = (10587076225 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G016082P07LogY * q11EdgeS005G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G016082P07LogY) * q11EdgeS005G016082P07LogP6) / ((1 : Rat) - (q11EdgeS005G016082P07LogY ^ 2))))) + ((q11EdgeS005G016082P07LogUp - q11EdgeS005G016082P07LogDown) / q11EdgeS005G016082P07LogDown)) + ((q11EdgeS005G016082P07LogK : Rat) * L2.hi))) = q11EdgeS005G016082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G016082P07LogValue : QI := ⟨((338786437257 : Rat) / 1099511627776), ((10587076225 : Rat) / 34359738368)⟩
theorem q11EdgeS005G016082P07LogValue_exact : logI q11EdgeS005G016082P07LogArgument = q11EdgeS005G016082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P07LogArgument q11EdgeS005G016082P07LogK q11EdgeS005G016082P07LogPositive q11EdgeS005G016082P07LogValue q11EdgeS005G016082P07LogK_exact q11EdgeS005G016082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P07LogArgument = N3.frac (601111721729137423854338905407020868169) (441711228679460399290393976386500390625) := by simp only [q11EdgeS005G016082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (441711228679460399290393976386500390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 441711228679460399290393976386500390625 < (601111721729137423854338905407020868169 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P07LogPositive.lo = N3.frac (338786437257) (1099511627776) := by simp only [q11EdgeS005G016082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P07LogPositive.hi = N3.frac (10587076225) (34359738368) := by simp only [q11EdgeS005G016082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P07LogValue.lo = N3.frac (338786437257) (1099511627776) := by simp only [q11EdgeS005G016082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P07LogValue.hi = N3.frac (10587076225) (34359738368) := by simp only [q11EdgeS005G016082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (338786437257 : Int) * 1099511627776 = (338786437257 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P07LogPositive.lo = q11EdgeS005G016082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10587076225 : Int) * 34359738368 = (10587076225 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P07LogPositive.hi = q11EdgeS005G016082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P07AtanMagnitude : Rat := ((10822035557836238237 : Rat) / 21999892456875000000)
def q11EdgeS005G016082P07AtanReduced : Rat := ((10822035557836238237 : Rat) / 21999892456875000000)
def q11EdgeS005G016082P07AtanRatio : Rat := ((-355821341202523526 : Rat) / 54821820471586238237)
def q11EdgeS005G016082P07AtanDown : Rat := ((-7136386547 : Rat) / 1099511627776)
def q11EdgeS005G016082P07AtanUp : Rat := ((-3568193273 : Rat) / 549755813888)
def q11EdgeS005G016082P07AtanIndex : Nat := 2
theorem q11EdgeS005G016082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P07AtanArgument = q11EdgeS005G016082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P07AtanArgument = N3.frac (-10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (21999892456875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-10822035557836238237 : Int) * 1 < (0 : Int) * 21999892456875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G016082P07AtanArgument) = N3.frac (10822035557836238237) (21999892456875000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-10822035557836238237) (21999892456875000000))
  have hBridge8 : q11EdgeS005G016082P07AtanMagnitude = N3.frac (10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10822035557836238237 : Int) * 21999892456875000000 = (10822035557836238237 : Int) * 21999892456875000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G016082P07AtanArgument) = q11EdgeS005G016082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G016082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P07AtanMagnitude = q11EdgeS005G016082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P07AtanMagnitude = N3.frac (10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (21999892456875000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (10822035557836238237 : Int) * 1 ≤ (1 : Int) * 21999892456875000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P07AtanReduced = N3.frac (10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10822035557836238237 : Int) * 21999892456875000000 = (10822035557836238237 : Int) * 21999892456875000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P07AtanMagnitude = q11EdgeS005G016082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P07AtanIndex_exact : atIdx q11EdgeS005G016082P07AtanReduced = q11EdgeS005G016082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P07AtanReduced = N3.frac (10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (21999892456875000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 21999892456875000000 ≤ (10822035557836238237 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (21999892456875000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 21999892456875000000 ≤ (10822035557836238237 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (21999892456875000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (10822035557836238237 : Int) * 8 < (5 : Int) * 21999892456875000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G016082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G016082P07AtanIndex]
theorem q11EdgeS005G016082P07AtanRatio_exact : (q11EdgeS005G016082P07AtanReduced - (q11EdgeS005G016082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P07AtanReduced * ((q11EdgeS005G016082P07AtanIndex : Rat) / 4)) = q11EdgeS005G016082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P07AtanReduced = N3.frac (10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G016082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G016082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G016082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10822035557836238237 : Int) * 2 - (1 : Int) * 21999892456875000000) * (21999892456875000000 : Int) = (-177910670601261763 : Int) * 21999892456875000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P07AtanReduced - ((q11EdgeS005G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-177910670601261763) (21999892456875000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43999784913750000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10822035557836238237 : Int) * (1 : Int) * (43999784913750000000 : Int) = (10822035557836238237 : Int) * 21999892456875000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P07AtanReduced * ((q11EdgeS005G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (10822035557836238237) (43999784913750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (43999784913750000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43999784913750000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 43999784913750000000 + (10822035557836238237 : Int) * 1) * (43999784913750000000 : Int) = (54821820471586238237 : Int) * 1 * 43999784913750000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P07AtanReduced * ((q11EdgeS005G016082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (54821820471586238237) (43999784913750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (21999892456875000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (43999784913750000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54821820471586238237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54821820471586238237 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-177910670601261763 : Int) * 43999784913750000000 * (54821820471586238237 : Int) = (-355821341202523526 : Int) * 21999892456875000000 * (54821820471586238237 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P07AtanReduced - ((q11EdgeS005G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P07AtanReduced * ((q11EdgeS005G016082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-355821341202523526) (54821820471586238237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P07AtanRatio = N3.frac (-355821341202523526) (54821820471586238237) := by simp only [q11EdgeS005G016082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (54821820471586238237 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (54821820471586238237 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-355821341202523526 : Int) * 54821820471586238237 = (-355821341202523526 : Int) * 54821820471586238237 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P07AtanReduced - ((q11EdgeS005G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P07AtanReduced * ((q11EdgeS005G016082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P07AtanDown_exact : rdn q11EdgeS005G016082P07AtanRatio = q11EdgeS005G016082P07AtanDown := by
  have hBridge1 : q11EdgeS005G016082P07AtanRatio = N3.frac (-355821341202523526) (54821820471586238237) := by simp only [q11EdgeS005G016082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (54821820471586238237 : Nat) := by decide +kernel
  have hInt3 : (-7136386547 : Int) * 54821820471586238237 ≤ (-355821341202523526 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-355821341202523526 : Int) * 1099511627776 < ((-7136386547 : Int)+1) * 54821820471586238237 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P07AtanRatio) = N3.frac (-7136386547) 1099511627776 := root129_rdn_cert (-7136386547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-7136386547 : Int) * 1099511627776 = (-7136386547 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P07AtanRatio) = q11EdgeS005G016082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P07AtanUp_exact : rup q11EdgeS005G016082P07AtanRatio = q11EdgeS005G016082P07AtanUp := by
  have hBridge1 : q11EdgeS005G016082P07AtanRatio = N3.frac (-355821341202523526) (54821820471586238237) := by simp only [q11EdgeS005G016082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (54821820471586238237 : Nat) := by decide +kernel
  have hInt3 : ((-7136386546 : Int)-1) * 54821820471586238237 < (-355821341202523526 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-355821341202523526 : Int) * 1099511627776 ≤ (-7136386546 : Int) * 54821820471586238237 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P07AtanRatio) = N3.frac (-7136386546) 1099511627776 := root129_rup_cert (-7136386546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P07AtanUp = N3.frac (-3568193273) (549755813888) := by simp only [q11EdgeS005G016082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-7136386546 : Int) * 549755813888 = (-3568193273 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P07AtanRatio) = q11EdgeS005G016082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P07AtanH0 : Rat := ((8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G016082P07AtanH1 : Rat := ((2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G016082P07AtanH2 : Rat := ((1224388173568280420634274331203380095716323769261619962159615925255208363613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G016082P07AtanH3 : Rat := ((144683921508545930812220090721677353083632154922159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G016082P07AtanH4 : Rat := ((13297725663644387098519055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G016082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P07AtanP1 : Rat := ((50928012948202583209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G016082P07AtanP2 : Rat := ((2593662502852289971286039820220568737681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G016082P07AtanP3 : Rat := ((132090077528528943061996772731218360692224049396272496198329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G016082P07AtanP4 : Rat := ((6727085178702005083436914590724579589316454540559107478598451482882189789257761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G016082P07AtanP5 : Rat := ((342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G016082P07AtanP6 : Rat := ((17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G016082P07AtanH6_exact : hsum (-q11EdgeS005G016082P07AtanDown ^ 2) 6 0 = q11EdgeS005G016082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge8 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (-50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P07AtanH5_exact : hsum (-q11EdgeS005G016082P07AtanDown ^ 2) 5 1 = q11EdgeS005G016082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge8 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (-50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-50928012948202583209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH6)) = q11EdgeS005G016082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P07AtanDown ^ 2) 5 0 q11EdgeS005G016082P07AtanH6 q11EdgeS005G016082P07AtanH5 q11EdgeS005G016082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9bc384805aec8fa3 : q11EdgeS005G016082P07AtanH4 = N3.frac (13297725663644387098519055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanH4_exact : hsum (-q11EdgeS005G016082P07AtanDown ^ 2) 4 2 = q11EdgeS005G016082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge8 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (-50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P07AtanH4 = N3.frac (13297725663644387098519055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bc384805aec8fa3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50928012948202583209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-50928012948202583209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH5) = N3.frac (-50928012948202583209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-50928012948202583209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297725663644387098519055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH5)) = N3.frac (13297725663644387098519055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297725663644387098519055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297725663644387098519055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH5)) = q11EdgeS005G016082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P07AtanDown ^ 2) 4 1 q11EdgeS005G016082P07AtanH5 q11EdgeS005G016082P07AtanH4 q11EdgeS005G016082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c2b4767d75324d3d : q11EdgeS005G016082P07AtanH3 = N3.frac (144683921508545930812220090721677353083632154922159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanH3_exact : hsum (-q11EdgeS005G016082P07AtanDown ^ 2) 3 3 = q11EdgeS005G016082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge8 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (-50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P07AtanH3 = N3.frac (144683921508545930812220090721677353083632154922159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2b4767d75324d3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P07AtanH4 = N3.frac (13297725663644387098519055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bc384805aec8fa3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-50928012948202583209 : Int) * (13297725663644387098519055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-677226744779727134958245319237980329309547495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH4) = N3.frac (-677226744779727134958245319237980329309547495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-677226744779727134958245319237980329309547495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144683921508545930812220090721677353083632154922159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH4)) = N3.frac (144683921508545930812220090721677353083632154922159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144683921508545930812220090721677353083632154922159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144683921508545930812220090721677353083632154922159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH4)) = q11EdgeS005G016082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P07AtanDown ^ 2) 3 2 q11EdgeS005G016082P07AtanH4 q11EdgeS005G016082P07AtanH3 q11EdgeS005G016082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2770af16cf9f23fb : q11EdgeS005G016082P07AtanH2 = N3.frac (1224388173568280420634274331203380095716323769261619962159615925255208363613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanH2_exact : hsum (-q11EdgeS005G016082P07AtanDown ^ 2) 2 4 = q11EdgeS005G016082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge8 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (-50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P07AtanH2 = N3.frac (1224388173568280420634274331203380095716323769261619962159615925255208363613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2770af16cf9f23fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P07AtanH3 = N3.frac (144683921508545930812220090721677353083632154922159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2b4767d75324d3d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-50928012948202583209 : Int) * (144683921508545930812220090721677353083632154922159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-7368464627983953390167362292487150424514254636795163731434448115428231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH3) = N3.frac (-7368464627983953390167362292487150424514254636795163731434448115428231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-7368464627983953390167362292487150424514254636795163731434448115428231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224388173568280420634274331203380095716323769261619962159615925255208363613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH3)) = N3.frac (1224388173568280420634274331203380095716323769261619962159615925255208363613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224388173568280420634274331203380095716323769261619962159615925255208363613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224388173568280420634274331203380095716323769261619962159615925255208363613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH3)) = q11EdgeS005G016082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P07AtanDown ^ 2) 2 3 q11EdgeS005G016082P07AtanH3 q11EdgeS005G016082P07AtanH2 q11EdgeS005G016082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58f0e09af11b962d : q11EdgeS005G016082P07AtanH1 = N3.frac (2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanH1_exact : hsum (-q11EdgeS005G016082P07AtanDown ^ 2) 1 5 = q11EdgeS005G016082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge8 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (-50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P07AtanH1 = N3.frac (2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58f0e09af11b962d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P07AtanH2 = N3.frac (1224388173568280420634274331203380095716323769261619962159615925255208363613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2770af16cf9f23fb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-50928012948202583209 : Int) * (1224388173568280420634274331203380095716323769261619962159615925255208363613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-62355656757111497109420320740333743045407925827352885855180184416577005310866460315388360374117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH2) = N3.frac (-62355656757111497109420320740333743045407925827352885855180184416577005310866460315388360374117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-62355656757111497109420320740333743045407925827352885855180184416577005310866460315388360374117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH2)) = N3.frac (2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH2)) = q11EdgeS005G016082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P07AtanDown ^ 2) 1 4 q11EdgeS005G016082P07AtanH2 q11EdgeS005G016082P07AtanH1 q11EdgeS005G016082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dcfacab2f528d3ac : q11EdgeS005G016082P07AtanH0 = N3.frac (8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanH0_exact : hsum (-q11EdgeS005G016082P07AtanDown ^ 2) 0 6 = q11EdgeS005G016082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge8 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (-50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P07AtanH0 = N3.frac (8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcfacab2f528d3ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P07AtanH1 = N3.frac (2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58f0e09af11b962d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-50928012948202583209 : Int) * (2467002670831894033669140650305092358623078315396106596402977876850247206271328968816205822051371163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-125639543963377054595734638779659532347503144337162186516990324918392322293435398416528949084862662417053468257050602067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH1) = N3.frac (-125639543963377054595734638779659532347503144337162186516990324918392322293435398416528949084862662417053468257050602067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-125639543963377054595734638779659532347503144337162186516990324918392322293435398416528949084862662417053468257050602067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH1)) = N3.frac (8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P07AtanDown ^ 2)) * q11EdgeS005G016082P07AtanH1)) = q11EdgeS005G016082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P07AtanDown ^ 2) 0 5 q11EdgeS005G016082P07AtanH1 q11EdgeS005G016082P07AtanH0 q11EdgeS005G016082P07AtanH1_exact hBridge33
theorem q11EdgeS005G016082P07AtanP0_exact : (q11EdgeS005G016082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_470d4c156520a514 : q11EdgeS005G016082P07AtanP1 = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanP1_exact : (q11EdgeS005G016082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P07AtanP1 = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_470d4c156520a514
  have hBridge2 : q11EdgeS005G016082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge10 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (50928012948202583209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P07AtanP0 * (q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50928012948202583209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (50928012948202583209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P07AtanP0 * (q11EdgeS005G016082P07AtanDown ^ 2)) = q11EdgeS005G016082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07AtanDown ^ 2) 0 q11EdgeS005G016082P07AtanP0 q11EdgeS005G016082P07AtanP1 q11EdgeS005G016082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0be6b1d347b7594b : q11EdgeS005G016082P07AtanP2 = N3.frac (2593662502852289971286039820220568737681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanP2_exact : (q11EdgeS005G016082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P07AtanP2 = N3.frac (2593662502852289971286039820220568737681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0be6b1d347b7594b
  have hBridge2 : q11EdgeS005G016082P07AtanP1 = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_470d4c156520a514
  have hBridge3 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge10 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50928012948202583209 : Int) * (50928012948202583209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2593662502852289971286039820220568737681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P07AtanP1 * (q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (2593662502852289971286039820220568737681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2593662502852289971286039820220568737681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2593662502852289971286039820220568737681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P07AtanP1 * (q11EdgeS005G016082P07AtanDown ^ 2)) = q11EdgeS005G016082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07AtanDown ^ 2) 1 q11EdgeS005G016082P07AtanP1 q11EdgeS005G016082P07AtanP2 q11EdgeS005G016082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_394717413adeaf66 : q11EdgeS005G016082P07AtanP3 = N3.frac (132090077528528943061996772731218360692224049396272496198329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanP3_exact : (q11EdgeS005G016082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P07AtanP3 = N3.frac (132090077528528943061996772731218360692224049396272496198329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_394717413adeaf66
  have hBridge2 : q11EdgeS005G016082P07AtanP2 = N3.frac (2593662502852289971286039820220568737681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0be6b1d347b7594b
  have hBridge3 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge10 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2593662502852289971286039820220568737681 : Int) * (50928012948202583209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (132090077528528943061996772731218360692224049396272496198329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P07AtanP2 * (q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (132090077528528943061996772731218360692224049396272496198329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132090077528528943061996772731218360692224049396272496198329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (132090077528528943061996772731218360692224049396272496198329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P07AtanP2 * (q11EdgeS005G016082P07AtanDown ^ 2)) = q11EdgeS005G016082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07AtanDown ^ 2) 2 q11EdgeS005G016082P07AtanP2 q11EdgeS005G016082P07AtanP3 q11EdgeS005G016082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa720a28736455af : q11EdgeS005G016082P07AtanP4 = N3.frac (6727085178702005083436914590724579589316454540559107478598451482882189789257761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanP4_exact : (q11EdgeS005G016082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P07AtanP4 = N3.frac (6727085178702005083436914590724579589316454540559107478598451482882189789257761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa720a28736455af
  have hBridge2 : q11EdgeS005G016082P07AtanP3 = N3.frac (132090077528528943061996772731218360692224049396272496198329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_394717413adeaf66
  have hBridge3 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge10 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132090077528528943061996772731218360692224049396272496198329 : Int) * (50928012948202583209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6727085178702005083436914590724579589316454540559107478598451482882189789257761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P07AtanP3 * (q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (6727085178702005083436914590724579589316454540559107478598451482882189789257761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6727085178702005083436914590724579589316454540559107478598451482882189789257761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6727085178702005083436914590724579589316454540559107478598451482882189789257761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P07AtanP3 * (q11EdgeS005G016082P07AtanDown ^ 2)) = q11EdgeS005G016082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07AtanDown ^ 2) 3 q11EdgeS005G016082P07AtanP3 q11EdgeS005G016082P07AtanP4 q11EdgeS005G016082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_512849b9cc280927 : q11EdgeS005G016082P07AtanP5 = N3.frac (342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanP5_exact : (q11EdgeS005G016082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P07AtanP5 = N3.frac (342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_512849b9cc280927
  have hBridge2 : q11EdgeS005G016082P07AtanP4 = N3.frac (6727085178702005083436914590724579589316454540559107478598451482882189789257761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa720a28736455af
  have hBridge3 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge10 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6727085178702005083436914590724579589316454540559107478598451482882189789257761 : Int) * (50928012948202583209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P07AtanP4 * (q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P07AtanP4 * (q11EdgeS005G016082P07AtanDown ^ 2)) = q11EdgeS005G016082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07AtanDown ^ 2) 4 q11EdgeS005G016082P07AtanP4 q11EdgeS005G016082P07AtanP5 q11EdgeS005G016082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6b362d8cb9458c6e : q11EdgeS005G016082P07AtanP6 = N3.frac (17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanP6_exact : (q11EdgeS005G016082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P07AtanP6 = N3.frac (17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b362d8cb9458c6e
  have hBridge2 : q11EdgeS005G016082P07AtanP5 = N3.frac (342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_512849b9cc280927
  have hBridge3 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7136386547 : Int) * (-7136386547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (50928012948202583209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P07AtanDown ^ 2) = (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanDown) := pow_two q11EdgeS005G016082P07AtanDown
  have hBridge10 : (q11EdgeS005G016082P07AtanDown ^ 2) = N3.frac (50928012948202583209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (342597081084597403225554797262128472933412826279427246306714654660164335069745726093944298951535049 : Int) * (50928012948202583209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P07AtanP5 * (q11EdgeS005G016082P07AtanDown ^ 2)) = N3.frac (17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P07AtanP5 * (q11EdgeS005G016082P07AtanDown ^ 2)) = q11EdgeS005G016082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P07AtanDown ^ 2) 5 q11EdgeS005G016082P07AtanP5 q11EdgeS005G016082P07AtanP6 q11EdgeS005G016082P07AtanP5_exact hBridge19
def q11EdgeS005G016082P07AtanSeries : QI := ⟨((-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883 : Rat) / (45045 * 2 ^ 520)), ((-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G016082P07AtanShifted : QI := ⟨((6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G016082P07AtanPositive : QI := ⟨((6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G016082P07AtanValue : QI := ⟨((-251324825475 : Rat) / 549755813888), ((-125662412737 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f45e9d67c0719006 : q11EdgeS005G016082P07AtanSeries.lo = N3.frac (-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40b64796fa44d012 : q11EdgeS005G016082P07AtanSeries.hi = N3.frac (-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanSeries_exact : atser q11EdgeS005G016082P07AtanRatio = q11EdgeS005G016082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P07AtanRatio q11EdgeS005G016082P07AtanDown q11EdgeS005G016082P07AtanUp q11EdgeS005G016082P07AtanH0 q11EdgeS005G016082P07AtanP6 q11EdgeS005G016082P07AtanSeries
    q11EdgeS005G016082P07AtanDown_exact q11EdgeS005G016082P07AtanUp_exact q11EdgeS005G016082P07AtanH0_exact q11EdgeS005G016082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P07AtanDown = N3.frac (-7136386547) (1099511627776) := by simp only [q11EdgeS005G016082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P07AtanUp = N3.frac (-3568193273) (549755813888) := by simp only [q11EdgeS005G016082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P07AtanH0 = N3.frac (8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcfacab2f528d3ac
  have hBridge7 : q11EdgeS005G016082P07AtanP6 = N3.frac (17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6b362d8cb9458c6e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-7136386547 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7136386547 : Int) * (8947370188027174886103164196351656485020083069008922309771717680088425617966061303993304620166592723262987437417313013945773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-63851892240865991327602878224976027820862627838497745794423052693265090350463161392395096469429817209122077491414917017610637824715831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanH0) = N3.frac (-63851892240865991327602878224976027820862627838497745794423052693265090350463161392395096469429817209122077491414917017610637824715831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G016082P07AtanDown) = N3.frac (7136386547) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7136386547) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7136386547 : Int) * (17447788581492786850918382621867693661227022358805065879601795014113045449228203717045837049400706071496671757702392241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (124514163707865337260432440337695197057897697874244679138638971655768012681071724539301306101697373220930068486942195618389581827 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G016082P07AtanDown) * q11EdgeS005G016082P07AtanP6) = N3.frac (124514163707865337260432440337695197057897697874244679138638971655768012681071724539301306101697373220930068486942195618389581827) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (124514163707865337260432440337695197057897697874244679138638971655768012681071724539301306101697373220930068486942195618389581827 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (124514163707865337260432440337695197057897697874244679138638971655768012681071724539301306101697373220930068486942195618389581827 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G016082P07AtanDown) * q11EdgeS005G016082P07AtanP6) / (13 : Rat)) = N3.frac (124514163707865337260432440337695197057897697874244679138638971655768012681071724539301306101697373220930068486942195618389581827) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-63851892240865991327602878224976027820862627838497745794423052693265090350463161392395096469429817209122077491414917017610637824715831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (124514163707865337260432440337695197057897697874244679138638971655768012681071724539301306101697373220930068486942195618389581827 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanH0) - (((-q11EdgeS005G016082P07AtanDown) * q11EdgeS005G016082P07AtanP6) / (13 : Rat))) = N3.frac (-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-63851892240865991327602878224976027820862627838497745794423052693265090350463161392395096469429817209122077491414917017610637824715831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (124514163707865337260432440337695197057897697874244679138638971655768012681071724539301306101697373220930068486942195618389581827 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1003498615096040695663204601755081297262998995468127074461703077794871578262349343737987708050073788376538635707021005239291664130187723189376900176161667708773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanH0) + (((-q11EdgeS005G016082P07AtanDown) * q11EdgeS005G016082P07AtanP6) / (13 : Rat))) = N3.frac (-1003498615096040695663204601755081297262998995468127074461703077794871578262349343737987708050073788376538635707021005239291664130187723189376900176161667708773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-3568193273 : Int) * 1099511627776 - (-7136386547 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G016082P07AtanUp - q11EdgeS005G016082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1003498615096040695663204601755081297262998995468127074461703077794871578262349343737987708050073788376538635707021005239291664130187723189376900176161667708773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanH0) + (((-q11EdgeS005G016082P07AtanDown) * q11EdgeS005G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P07AtanUp - q11EdgeS005G016082P07AtanDown)) = N3.frac (-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G016082P07AtanSeries.lo = N3.frac (-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f45e9d67c0719006
  have hBridge53 : q11EdgeS005G016082P07AtanSeries.hi = N3.frac (-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40b64796fa44d012
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanH0) - (((-q11EdgeS005G016082P07AtanDown) * q11EdgeS005G016082P07AtanP6) / (13 : Rat))) = q11EdgeS005G016082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G016082P07AtanDown * q11EdgeS005G016082P07AtanH0) + (((-q11EdgeS005G016082P07AtanDown) * q11EdgeS005G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P07AtanUp - q11EdgeS005G016082P07AtanDown)) = q11EdgeS005G016082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6e128f69793aa0aa : q11EdgeS005G016082P07AtanShifted.lo = N3.frac (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71f9657f7e4ad837 : q11EdgeS005G016082P07AtanShifted.hi = N3.frac (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanShifted_exact : atanS q11EdgeS005G016082P07AtanReduced = q11EdgeS005G016082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P07AtanReduced q11EdgeS005G016082P07AtanRatio q11EdgeS005G016082P07AtanIndex q11EdgeS005G016082P07AtanSeries q11EdgeS005G016082P07AtanShifted
    q11EdgeS005G016082P07AtanIndex_exact q11EdgeS005G016082P07AtanRatio_exact q11EdgeS005G016082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P07AtanSeries.lo = N3.frac (-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f45e9d67c0719006
  have hBridge9 : q11EdgeS005G016082P07AtanSeries.hi = N3.frac (-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40b64796fa44d012
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1003498615096040695663204602617964451758505782682923886001930793406102624530864970168755781624546116256365686764379056524054460551233097803886315811601469769883 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G016082P07AtanSeries.lo) = N3.frac (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-1003498614955421532214220731692497250046965819225681471125359452304420853016024473762851365691754599964043639866126601126927902801862269124903359364539826730853 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G016082P07AtanSeries.hi) = N3.frac (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082P07AtanShifted.lo = N3.frac (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e128f69793aa0aa
  have hBridge21 : q11EdgeS005G016082P07AtanShifted.hi = N3.frac (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71f9657f7e4ad837
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G016082P07AtanSeries.lo) = q11EdgeS005G016082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G016082P07AtanSeries.hi) = q11EdgeS005G016082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6ef1db64baa6b383 : q11EdgeS005G016082P07AtanPositive.lo = N3.frac (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b8758873c42460a : q11EdgeS005G016082P07AtanPositive.hi = N3.frac (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P07AtanPositive_exact : atanP q11EdgeS005G016082P07AtanMagnitude = q11EdgeS005G016082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P07AtanMagnitude q11EdgeS005G016082P07AtanReduced q11EdgeS005G016082P07AtanShifted q11EdgeS005G016082P07AtanPositive
    q11EdgeS005G016082P07AtanReduced_exact q11EdgeS005G016082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P07AtanMagnitude = N3.frac (10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (21999892456875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (10822035557836238237 : Int) * 1 ≤ (1 : Int) * 21999892456875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P07AtanShifted.lo = N3.frac (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e128f69793aa0aa
  have hBridge10 : q11EdgeS005G016082P07AtanShifted.hi = N3.frac (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71f9657f7e4ad837
  have hBridge11 : q11EdgeS005G016082P07AtanPositive.lo = N3.frac (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ef1db64baa6b383
  have hBridge12 : q11EdgeS005G016082P07AtanPositive.hi = N3.frac (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b8758873c42460a
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P07AtanShifted.lo = q11EdgeS005G016082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P07AtanShifted.hi = q11EdgeS005G016082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P07AtanValue_exact : atanI q11EdgeS005G016082P07AtanArgument = q11EdgeS005G016082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P07AtanArgument q11EdgeS005G016082P07AtanMagnitude q11EdgeS005G016082P07AtanPositive q11EdgeS005G016082P07AtanValue
    q11EdgeS005G016082P07AtanMagnitude_exact q11EdgeS005G016082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P07AtanArgument = N3.frac (-10822035557836238237) (21999892456875000000) := by simp only [q11EdgeS005G016082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (21999892456875000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-10822035557836238237 : Int) * 1 < (0 : Int) * 21999892456875000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P07AtanPositive.lo = N3.frac (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ef1db64baa6b383
  have hBridge10 : q11EdgeS005G016082P07AtanPositive.hi = N3.frac (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b8758873c42460a
  have hBridge11 : (-q11EdgeS005G016082P07AtanPositive.hi) = N3.frac (-1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-502649650950 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2608279783445472020906878613459561875280173292813901412824526513173587740524045468693097752558017952747833301813364192204233684272482884720942474144261143033968423736593874944 rfl
  have hInt14 : (-1348155468452231749480521123360335996120283895803184635596688515204828702799504950645150921937047197986790660166147784408898608909260499377451201831831212333352318943949314031 : Int) * 1099511627776 < ((-502649650950 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 340717815208162189788003984412422200951799526466295656020970680344219196656925837801240273618389102429400511917154675767970142149705265880801196361007695366031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G016082P07AtanPositive.hi)) = N3.frac (-502649650950) 1099511627776 := root129_rdn_cert (-502649650950 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G016082P07AtanPositive.lo) = N3.frac (-6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-502649650948 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13041398933439645945030112213221918433752348836452929312111639902115325634111151600815852020163537769135175200289419356579531792206790232096984217683664736475607823151332851711 rfl
  have hInt19 : (-6740777342247748258930277785893309117734329270561356881061471999008346912931133065864475044610232821377143646937740220413747851644435063691748574655430508044582687463411632213 : Int) * 1099511627776 ≤ (-502649650948 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1703589059828525108444300776138001947407515259948056032115846065473709051793704931655838110718497506750993868363174983281487339904150520911734134842679455524392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G016082P07AtanPositive.lo)) = N3.frac (-502649650948) 1099511627776 := root129_rup_cert (-502649650948 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G016082P07AtanValue.lo = N3.frac (-251324825475) (549755813888) := by simp only [q11EdgeS005G016082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G016082P07AtanValue.hi = N3.frac (-125662412737) (274877906944) := by simp only [q11EdgeS005G016082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-502649650950 : Int) * 549755813888 = (-251324825475 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G016082P07AtanPositive.hi)) = q11EdgeS005G016082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-502649650948 : Int) * 274877906944 = (-125662412737 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G016082P07AtanPositive.lo)) = q11EdgeS005G016082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G016082P07 : EV := ⟨⟨((-5902764525 : Rat) / 137438953472), ((-2951382231 : Rat) / 68719476736)⟩, ⟨((338786437257 : Rat) / 2199023255552), ((10587076225 : Rat) / 68719476736)⟩, ⟨((-251324825475 : Rat) / 549755813888), ((-125662412737 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G016082P07AtU_exact : edge q11EdgeS005G016082P07U q11EdgeS005G016082Y = q11EdgeS005G016082P07 := by
  refine q11Edge082_exact q11EdgeS005G016082P07U q11EdgeS005G016082Y q11EdgeS005G016082P07LogArgument q11EdgeS005G016082P07AtanArgument q11EdgeS005G016082P07LogValue q11EdgeS005G016082P07AtanValue q11EdgeS005G016082P07
    q11EdgeS005G016082P07LogArgument_exact q11EdgeS005G016082P07AtanArgument_exact q11EdgeS005G016082P07LogValue_exact q11EdgeS005G016082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P07U = N3.frac (-10822035557836238237) (21016927194037200625) := by simp only [q11EdgeS005G016082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (21016927194037200625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-10822035557836238237 : Int) * 1 < (0 : Int) * 21016927194037200625 := by decide +kernel
  have hBridge19 : q11EdgeS005G016082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P07LogValue.lo = N3.frac (338786437257) (1099511627776) := by simp only [q11EdgeS005G016082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P07LogValue.hi = N3.frac (10587076225) (34359738368) := by simp only [q11EdgeS005G016082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (338786437257 : Int) * (2199023255552 : Int) = (338786437257 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.lo) = N3.frac (338786437257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (10587076225 : Int) * (68719476736 : Int) = (10587076225 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.hi) = N3.frac (10587076225) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P07AtanValue.lo = N3.frac (-251324825475) (549755813888) := by simp only [q11EdgeS005G016082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P07AtanValue.hi = N3.frac (-125662412737) (274877906944) := by simp only [q11EdgeS005G016082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((10587076225 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-58132400511 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.hi) - (1 : Rat)) = N3.frac (-58132400511) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21016927194037200625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1444272239372845166268252160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-10822035557836238237 : Int) * (-58132400511 : Int) * (1444272239372845166268252160000 : Int) = (629110905392419505742896539107 : Int) * 21016927194037200625 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.hi) - (1 : Rat))) = N3.frac (629110905392419505742896539107) (1444272239372845166268252160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (-251324825475 : Int) * (288854447874569033253650432 : Int) = (-138227978304821958472265625 : Int) * 33627083510459521 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P07AtanValue.lo) = N3.frac (-138227978304821958472265625) (288854447874569033253650432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1444272239372845166268252160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1444272239372845166268252160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((629110905392419505742896539107 : Int) * 288854447874569033253650432 + (-138227978304821958472265625 : Int) * 1444272239372845166268252160000) * (1444272239372845166268252160000 : Int) = (-62028986131690286618431585893 : Int) * 1444272239372845166268252160000 * 288854447874569033253650432 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P07AtanValue.lo)) = N3.frac (-62028986131690286618431585893) (1444272239372845166268252160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((338786437257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1860236818295 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1860236818295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21016927194037200625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9243342331986209064116813824000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-10822035557836238237 : Int) * (-1860236818295 : Int) * (9243342331986209064116813824000 : Int) = (4026309798716927854529700029183 : Int) * 21016927194037200625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.lo) - (1 : Rat))) = N3.frac (4026309798716927854529700029183) (9243342331986209064116813824000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (144427223937284516626825216 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (-125662412737 : Int) * (144427223937284516626825216 : Int) = (-69113989152135980580421875 : Int) * 33627083510459521 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P07AtanValue.hi) = N3.frac (-69113989152135980580421875) (144427223937284516626825216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9243342331986209064116813824000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (144427223937284516626825216 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9243342331986209064116813824000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4026309798716927854529700029183 : Int) * 144427223937284516626825216 + (-69113989152135980580421875 : Int) * 9243342331986209064116813824000) * (9243342331986209064116813824000 : Int) = (-396985507019774902617299970817 : Int) * 9243342331986209064116813824000 * 144427223937284516626825216 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P07AtanValue.hi)) = N3.frac (-396985507019774902617299970817) (9243342331986209064116813824000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1444272239372845166268252160000 : Nat) := by decide +kernel
  have hInt79 : (-47222116200 : Int) * 1444272239372845166268252160000 ≤ (-62028986131690286618431585893 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-62028986131690286618431585893 : Int) * 1099511627776 < ((-47222116200 : Int)+1) * 1444272239372845166268252160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P07AtanValue.lo))) = N3.frac (-47222116200) 1099511627776 := root129_rdn_cert (-47222116200 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9243342331986209064116813824000 : Nat) := by decide +kernel
  have hInt83 : ((-47222115696 : Int)-1) * 9243342331986209064116813824000 < (-396985507019774902617299970817 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-396985507019774902617299970817 : Int) * 1099511627776 ≤ (-47222115696 : Int) * 9243342331986209064116813824000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P07AtanValue.hi))) = N3.frac (-47222115696) 1099511627776 := root129_rup_cert (-47222115696 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P07.g.lo = N3.frac (-5902764525) (137438953472) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-47222116200 : Int) * 137438953472 = (-5902764525 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P07AtanValue.lo))) = q11EdgeS005G016082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P07.g.hi = N3.frac (-2951382231) (68719476736) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-47222115696 : Int) * 68719476736 = (-2951382231 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P07AtanValue.hi))) = q11EdgeS005G016082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P07.l.lo = N3.frac (338786437257) (2199023255552) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (338786437257 : Int) * 2199023255552 = (338786437257 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.lo) = q11EdgeS005G016082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P07.l.hi = N3.frac (10587076225) (68719476736) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (10587076225 : Int) * 68719476736 = (10587076225 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P07LogValue.hi) = q11EdgeS005G016082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P07.a.lo = N3.frac (-251324825475) (549755813888) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-251324825475 : Int) * 549755813888 = (-251324825475 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P07AtanValue.lo = q11EdgeS005G016082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P07.a.hi = N3.frac (-125662412737) (274877906944) := by simp only [q11EdgeS005G016082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-125662412737 : Int) * 274877906944 = (-125662412737 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P07AtanValue.hi = q11EdgeS005G016082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P07_exact : edge (q11EdgeS005G016082X - pinnedEdge 7) q11EdgeS005G016082Y = q11EdgeS005G016082P07 := by
  rw [q11EdgeS005G016082P07U_exact]
  exact q11EdgeS005G016082P07AtU_exact

end Li2Lean.P0.Q11Data
end
