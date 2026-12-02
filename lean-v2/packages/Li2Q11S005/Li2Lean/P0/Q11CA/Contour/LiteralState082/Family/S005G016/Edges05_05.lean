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

def q11EdgeS005G016082P05U : Rat := ((-22271215037307752323 : Rat) / 84067708776148802500)
def q11EdgeS005G016082P05LogArgument : Rat := ((8239931309063051327452683273394311896329 : Rat) / 7067379658871366388646303622184006250000)
def q11EdgeS005G016082P05AtanArgument : Rat := ((-22271215037307752323 : Rat) / 87999569827500000000)
theorem q11EdgeS005G016082P05U_exact : q11EdgeS005G016082X - pinnedEdge 5 = q11EdgeS005G016082P05U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 32 - (28 : Int) * 168135417552297605000) * (84067708776148802500 : Int) = (-22271215037307752323 : Int) * 168135417552297605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X - pinnedEdge 5) = N3.frac (-22271215037307752323) (84067708776148802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082P05U = N3.frac (-22271215037307752323) (84067708776148802500) := by simp only [q11EdgeS005G016082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-22271215037307752323 : Int) * 84067708776148802500 = (-22271215037307752323 : Int) * 84067708776148802500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X - pinnedEdge 5) = q11EdgeS005G016082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082P05LogArgument_exact : q11EdgeS005G016082P05U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082P05LogArgument := by
  have hBridge1 : q11EdgeS005G016082P05U = N3.frac (-22271215037307752323) (84067708776148802500) := by simp only [q11EdgeS005G016082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-22271215037307752323 : Int) * (-22271215037307752323 : Int) * (7067379658871366388646303622184006250000 : Int) = (496007019238002947696433273394311896329 : Int) * 84067708776148802500 * 84067708776148802500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P05U * q11EdgeS005G016082P05U) = N3.frac (496007019238002947696433273394311896329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05U ^ 2) = (q11EdgeS005G016082P05U * q11EdgeS005G016082P05U) := pow_two q11EdgeS005G016082P05U
  have hBridge8 : (q11EdgeS005G016082P05U ^ 2) = N3.frac (496007019238002947696433273394311896329) (7067379658871366388646303622184006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35199827931000000 : Int) * (35199827931000000 : Int) * (1130780745419418622183408579549441 : Int) = (1239027886372007740761000000000000 : Int) * 33627083510459521 * 33627083510459521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G016082Y * q11EdgeS005G016082Y) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G016082Y ^ 2) = (q11EdgeS005G016082Y * q11EdgeS005G016082Y) := pow_two q11EdgeS005G016082Y
  have hBridge16 : (q11EdgeS005G016082Y ^ 2) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := hBridge15.trans hBridge14
  have hInt17 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((496007019238002947696433273394311896329 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 7067379658871366388646303622184006250000) * (7067379658871366388646303622184006250000 : Int) = (8239931309063051327452683273394311896329 : Int) * 7067379658871366388646303622184006250000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082P05U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082P05LogArgument = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8239931309063051327452683273394311896329 : Int) * 7067379658871366388646303622184006250000 = (8239931309063051327452683273394311896329 : Int) * 7067379658871366388646303622184006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082P05U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082P05AtanArgument_exact : q11EdgeS005G016082P05U / q11EdgeS005G016082Y = q11EdgeS005G016082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G016082P05U = N3.frac (-22271215037307752323) (84067708776148802500) := by simp only [q11EdgeS005G016082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-22271215037307752323 : Int) * 33627083510459521 * (87999569827500000000 : Int) = (-22271215037307752323 : Int) * 84067708776148802500 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P05U / q11EdgeS005G016082Y) = N3.frac (-22271215037307752323) (87999569827500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082P05AtanArgument = N3.frac (-22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-22271215037307752323 : Int) * 87999569827500000000 = (-22271215037307752323 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P05U / q11EdgeS005G016082Y) = q11EdgeS005G016082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082P05LogK : Int := 0
def q11EdgeS005G016082P05LogDown : Rat := ((80120751287 : Rat) / 68719476736)
def q11EdgeS005G016082P05LogUp : Rat := ((1281932020593 : Rat) / 1099511627776)
def q11EdgeS005G016082P05LogY : Rat := ((11401274551 : Rat) / 148840228023)
theorem q11EdgeS005G016082P05LogK_exact : logRed q11EdgeS005G016082P05LogArgument = q11EdgeS005G016082P05LogK := by
  have hBridge1 : q11EdgeS005G016082P05LogArgument = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7067379658871366388646303622184006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2489960371847491350504586571768813487769 : Int) * 8239931309063051327452683273394311896329 + (-2903070645222549790852955091516339976134 : Int) * 7067379658871366388646303622184006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082P05LogArgument.num = (8239931309063051327452683273394311896329 : Int) ∧ q11EdgeS005G016082P05LogArgument.den = (7067379658871366388646303622184006250000 : Nat) := N3.canonical hInt2 (2489960371847491350504586571768813487769) (-2903070645222549790852955091516339976134) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8239931309063051327452683273394311896329 := by decide +kernel
  have hInt6 : (8239931309063051327452683273394311896329 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8239931309063051327452683273394311896329 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7067379658871366388646303622184006250000 := by decide +kernel
  have hInt9 : (7067379658871366388646303622184006250000 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 7067379658871366388646303622184006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8239931309063051327452683273394311896329 : Int) * 1 * (7067379658871366388646303622184006250000 : Int) = (8239931309063051327452683273394311896329 : Int) * 7067379658871366388646303622184006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P05LogArgument / pow2z (0 : Int)) = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7067379658871366388646303622184006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (8239931309063051327452683273394311896329 : Int) * 3 ≤ (4 : Int) * 7067379658871366388646303622184006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7067379658871366388646303622184006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7067379658871366388646303622184006250000 ≤ (8239931309063051327452683273394311896329 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8239931309063051327452683273394311896329 : Int) - (Nat.log2 7067379658871366388646303622184006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G016082P05LogDown_exact : rdn (q11EdgeS005G016082P05LogArgument / pow2z q11EdgeS005G016082P05LogK) = q11EdgeS005G016082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogArgument = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8239931309063051327452683273394311896329 : Int) * 1 * (7067379658871366388646303622184006250000 : Int) = (8239931309063051327452683273394311896329 : Int) * 7067379658871366388646303622184006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P05LogArgument / pow2z q11EdgeS005G016082P05LogK) = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7067379658871366388646303622184006250000 : Nat) := by decide +kernel
  have hInt17 : (1281932020592 : Int) * 7067379658871366388646303622184006250000 ≤ (8239931309063051327452683273394311896329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8239931309063051327452683273394311896329 : Int) * 1099511627776 < ((1281932020592 : Int)+1) * 7067379658871366388646303622184006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082P05LogArgument / pow2z q11EdgeS005G016082P05LogK)) = N3.frac (1281932020592) 1099511627776 := root129_rdn_cert (1281932020592 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P05LogDown = N3.frac (80120751287) (68719476736) := by simp only [q11EdgeS005G016082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1281932020592 : Int) * 68719476736 = (80120751287 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082P05LogArgument / pow2z q11EdgeS005G016082P05LogK)) = q11EdgeS005G016082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P05LogUp_exact : rup (q11EdgeS005G016082P05LogArgument / pow2z q11EdgeS005G016082P05LogK) = q11EdgeS005G016082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G016082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogArgument = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7067379658871366388646303622184006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8239931309063051327452683273394311896329 : Int) * 1 * (7067379658871366388646303622184006250000 : Int) = (8239931309063051327452683273394311896329 : Int) * 7067379658871366388646303622184006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P05LogArgument / pow2z q11EdgeS005G016082P05LogK) = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7067379658871366388646303622184006250000 : Nat) := by decide +kernel
  have hInt17 : ((1281932020593 : Int)-1) * 7067379658871366388646303622184006250000 < (8239931309063051327452683273394311896329 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8239931309063051327452683273394311896329 : Int) * 1099511627776 ≤ (1281932020593 : Int) * 7067379658871366388646303622184006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082P05LogArgument / pow2z q11EdgeS005G016082P05LogK)) = N3.frac (1281932020593) 1099511627776 := root129_rup_cert (1281932020593 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082P05LogUp = N3.frac (1281932020593) (1099511627776) := by simp only [q11EdgeS005G016082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1281932020593 : Int) * 1099511627776 = (1281932020593 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082P05LogArgument / pow2z q11EdgeS005G016082P05LogK)) = q11EdgeS005G016082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082P05LogY_exact : logCoordinate q11EdgeS005G016082P05LogDown = q11EdgeS005G016082P05LogY := by
  have hBridge1 : q11EdgeS005G016082P05LogDown = N3.frac (80120751287) (68719476736) := by simp only [q11EdgeS005G016082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((80120751287 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (11401274551 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082P05LogDown - (1 : Rat)) = N3.frac (11401274551) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((80120751287 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148840228023 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082P05LogDown + (1 : Rat)) = N3.frac (148840228023) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11401274551 : Int) * 68719476736 * (148840228023 : Int) = (11401274551 : Int) * 68719476736 * (148840228023 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082P05LogDown - (1 : Rat)) / (q11EdgeS005G016082P05LogDown + (1 : Rat))) = N3.frac (11401274551) (148840228023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082P05LogDown = ((q11EdgeS005G016082P05LogDown - (1 : Rat)) / (q11EdgeS005G016082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082P05LogDown = N3.frac (11401274551) (148840228023) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11401274551 : Int) * 148840228023 = (11401274551 : Int) * 148840228023 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082P05LogDown = q11EdgeS005G016082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082P05LogH0 : Rat := ((76234548585443623163025056651981465434918786075771137738269773687969118698981558624969788857317390599457627191844 : Rat) / 76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995)
def q11EdgeS005G016082P05LogH1 : Rat := ((1148870382645234467769692893252325054909170693330196681654356592856312477000334228906658449 : Rat) / 3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155)
def q11EdgeS005G016082P05LogH2 : Rat := ((31136776062253000822081207509312600417782197657218607290811487973664 : Rat) / 155031134613680520110969100902990440477914711283164329034908849076195)
def q11EdgeS005G016082P05LogH3 : Rat := ((200861731169744954100762493235942133265285685 : Rat) / 1399613967103241192397657912961355611196627991)
def q11EdgeS005G016082P05LogH4 : Rat := ((3022931479133462983188 : Rat) / 27076394250813886597091)
def q11EdgeS005G016082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P05LogP1 : Rat := ((129989061387280251601 : Rat) / 22153413477938634488529)
def q11EdgeS005G016082P05LogP2 : Rat := ((16897156080346113648901466602133863063201 : Rat) / 490773728724513145386191735713722097432583841)
def q11EdgeS005G016082P05LogP3 : Rat := ((2196445458998566726357795190243341618820382694859563844434801 : Rat) / 10872313336543828683106923959430498423126486245832303594655945259889)
def q11EdgeS005G016082P05LogP4 : Rat := ((285513883603577639093932598092282178157750476717196677899948152745693554920366401 : Rat) / 240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281)
def q11EdgeS005G016082P05LogP5 : Rat := ((37113681742666242223989365835341941947475348913992670003747334264590553898057737160743072298386858001 : Rat) / 5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649)
def q11EdgeS005G016082P05LogP6 : Rat := ((4824372654355424466234151763997391046328492741263465988826325810828284877502092996197549783159723906127322774059139909601 : Rat) / 118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321)
theorem q11EdgeS005G016082P05LogH6_exact : hsum (q11EdgeS005G016082P05LogY ^ 2) 6 0 = q11EdgeS005G016082P05LogH6 := by
  have hBridge1 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge8 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082P05LogH5_exact : hsum (q11EdgeS005G016082P05LogY ^ 2) 5 1 = q11EdgeS005G016082P05LogH5 := by
  have hBridge1 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge8 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129989061387280251601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22153413477938634488529 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH6)) = q11EdgeS005G016082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 5 0 q11EdgeS005G016082P05LogH6 q11EdgeS005G016082P05LogH5 q11EdgeS005G016082P05LogH6_exact hBridge32
theorem q11EdgeS005G016082P05LogH4_exact : hsum (q11EdgeS005G016082P05LogY ^ 2) 4 2 = q11EdgeS005G016082P05LogH4 := by
  have hBridge1 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge8 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogH4 = N3.frac (3022931479133462983188) (27076394250813886597091) := by simp only [q11EdgeS005G016082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (243687548257324979373819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129989061387280251601 : Int) * (1 : Int) * (243687548257324979373819 : Int) = (129989061387280251601 : Int) * 22153413477938634488529 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH5) = N3.frac (129989061387280251601) (243687548257324979373819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (243687548257324979373819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27076394250813886597091 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 243687548257324979373819 + (129989061387280251601 : Int) * 9) * (27076394250813886597091 : Int) = (3022931479133462983188 : Int) * 9 * 243687548257324979373819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH5)) = N3.frac (3022931479133462983188) (27076394250813886597091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27076394250813886597091 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27076394250813886597091 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3022931479133462983188 : Int) * 27076394250813886597091 = (3022931479133462983188 : Int) * 27076394250813886597091 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH5)) = q11EdgeS005G016082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 4 1 q11EdgeS005G016082P05LogH5 q11EdgeS005G016082P05LogH4 q11EdgeS005G016082P05LogH5_exact hBridge32
theorem q11EdgeS005G016082P05LogH3_exact : hsum (q11EdgeS005G016082P05LogY ^ 2) 3 3 = q11EdgeS005G016082P05LogH3 := by
  have hBridge1 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge8 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogH3 = N3.frac (200861731169744954100762493235942133265285685) (1399613967103241192397657912961355611196627991) := by simp only [q11EdgeS005G016082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P05LogH4 = N3.frac (3022931479133462983188) (27076394250813886597091) := by simp only [q11EdgeS005G016082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27076394250813886597091 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (199944852443320170342522558994479373028089713 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129989061387280251601 : Int) * (3022931479133462983188 : Int) * (199944852443320170342522558994479373028089713 : Int) = (130982675203540536891419177351822891027996 : Int) * 22153413477938634488529 * 27076394250813886597091 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH4) = N3.frac (130982675203540536891419177351822891027996) (199944852443320170342522558994479373028089713) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (199944852443320170342522558994479373028089713 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1399613967103241192397657912961355611196627991 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 199944852443320170342522558994479373028089713 + (130982675203540536891419177351822891027996 : Int) * 7) * (1399613967103241192397657912961355611196627991 : Int) = (200861731169744954100762493235942133265285685 : Int) * 7 * 199944852443320170342522558994479373028089713 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH4)) = N3.frac (200861731169744954100762493235942133265285685) (1399613967103241192397657912961355611196627991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1399613967103241192397657912961355611196627991 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1399613967103241192397657912961355611196627991 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (200861731169744954100762493235942133265285685 : Int) * 1399613967103241192397657912961355611196627991 = (200861731169744954100762493235942133265285685 : Int) * 1399613967103241192397657912961355611196627991 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH4)) = q11EdgeS005G016082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 3 2 q11EdgeS005G016082P05LogH4 q11EdgeS005G016082P05LogH3 q11EdgeS005G016082P05LogH4_exact hBridge32
theorem q11EdgeS005G016082P05LogH2_exact : hsum (q11EdgeS005G016082P05LogY ^ 2) 2 4 = q11EdgeS005G016082P05LogH2 := by
  have hBridge1 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge8 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogH2 = N3.frac (31136776062253000822081207509312600417782197657218607290811487973664) (155031134613680520110969100902990440477914711283164329034908849076195) := by simp only [q11EdgeS005G016082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P05LogH3 = N3.frac (200861731169744954100762493235942133265285685) (1399613967103241192397657912961355611196627991) := by simp only [q11EdgeS005G016082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1399613967103241192397657912961355611196627991 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31006226922736104022193820180598088095582942256632865806981769815239 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129989061387280251601 : Int) * (200861731169744954100762493235942133265285685 : Int) * (31006226922736104022193820180598088095582942256632865806981769815239 : Int) = (26109827903379359977477465742902464439851080117148296765943631685 : Int) * 22153413477938634488529 * 1399613967103241192397657912961355611196627991 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH3) = N3.frac (26109827903379359977477465742902464439851080117148296765943631685) (31006226922736104022193820180598088095582942256632865806981769815239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31006226922736104022193820180598088095582942256632865806981769815239 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (155031134613680520110969100902990440477914711283164329034908849076195 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31006226922736104022193820180598088095582942256632865806981769815239 + (26109827903379359977477465742902464439851080117148296765943631685 : Int) * 5) * (155031134613680520110969100902990440477914711283164329034908849076195 : Int) = (31136776062253000822081207509312600417782197657218607290811487973664 : Int) * 5 * 31006226922736104022193820180598088095582942256632865806981769815239 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH3)) = N3.frac (31136776062253000822081207509312600417782197657218607290811487973664) (155031134613680520110969100902990440477914711283164329034908849076195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155031134613680520110969100902990440477914711283164329034908849076195 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (155031134613680520110969100902990440477914711283164329034908849076195 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31136776062253000822081207509312600417782197657218607290811487973664 : Int) * 155031134613680520110969100902990440477914711283164329034908849076195 = (31136776062253000822081207509312600417782197657218607290811487973664 : Int) * 155031134613680520110969100902990440477914711283164329034908849076195 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH3)) = q11EdgeS005G016082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 2 3 q11EdgeS005G016082P05LogH3 q11EdgeS005G016082P05LogH2 q11EdgeS005G016082P05LogH3_exact hBridge32
theorem q11EdgeS005G016082P05LogH1_exact : hsum (q11EdgeS005G016082P05LogY ^ 2) 1 5 = q11EdgeS005G016082P05LogH1 := by
  have hBridge1 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge8 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogH1 = N3.frac (1148870382645234467769692893252325054909170693330196681654356592856312477000334228906658449) (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155) := by simp only [q11EdgeS005G016082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P05LogH2 = N3.frac (31136776062253000822081207509312600417782197657218607290811487973664) (155031134613680520110969100902990440477914711283164329034908849076195) := by simp only [q11EdgeS005G016082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (155031134613680520110969100902990440477914711283164329034908849076195 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129989061387280251601 : Int) * (31136776062253000822081207509312600417782197657218607290811487973664 : Int) * (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 : Int) = (4047440294958203588727900427174563564436190016336513856566674235153662127405779581836064 : Int) * 22153413477938634488529 * 155031134613680520110969100902990440477914711283164329034908849076195 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH2) = N3.frac (4047440294958203588727900427174563564436190016336513856566674235153662127405779581836064) (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 + (4047440294958203588727900427174563564436190016336513856566674235153662127405779581836064 : Int) * 3) * (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 : Int) = (1148870382645234467769692893252325054909170693330196681654356592856312477000334228906658449 : Int) * 3 * 3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH2)) = N3.frac (1148870382645234467769692893252325054909170693330196681654356592856312477000334228906658449) (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1148870382645234467769692893252325054909170693330196681654356592856312477000334228906658449 : Int) * 3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 = (1148870382645234467769692893252325054909170693330196681654356592856312477000334228906658449 : Int) * 3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH2)) = q11EdgeS005G016082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 1 4 q11EdgeS005G016082P05LogH2 q11EdgeS005G016082P05LogH1 q11EdgeS005G016082P05LogH2_exact hBridge32
theorem q11EdgeS005G016082P05LogH0_exact : hsum (q11EdgeS005G016082P05LogY ^ 2) 0 6 = q11EdgeS005G016082P05LogH0 := by
  have hBridge1 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge8 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082P05LogH0 = N3.frac (76234548585443623163025056651981465434918786075771137738269773687969118698981558624969788857317390599457627191844) (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995) := by simp only [q11EdgeS005G016082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082P05LogH1 = N3.frac (1148870382645234467769692893252325054909170693330196681654356592856312477000334228906658449) (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155) := by simp only [q11EdgeS005G016082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (129989061387280251601 : Int) * (1148870382645234467769692893252325054909170693330196681654356592856312477000334228906658449 : Int) * (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 : Int) = (149340582695699535438000692053726958975678621158170995908739923506465889007023358435500554365289400272892426849 : Int) * 22153413477938634488529 * 3434468827050828792542894978475451474034203509941580503393369755863476444618785347974467155 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH1) = N3.frac (149340582695699535438000692053726958975678621158170995908739923506465889007023358435500554365289400272892426849) (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 + (149340582695699535438000692053726958975678621158170995908739923506465889007023358435500554365289400272892426849 : Int) * 1) * (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 : Int) = (76234548585443623163025056651981465434918786075771137738269773687969118698981558624969788857317390599457627191844 : Int) * 1 * 76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH1)) = N3.frac (76234548585443623163025056651981465434918786075771137738269773687969118698981558624969788857317390599457627191844) (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76234548585443623163025056651981465434918786075771137738269773687969118698981558624969788857317390599457627191844 : Int) * 76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 = (76234548585443623163025056651981465434918786075771137738269773687969118698981558624969788857317390599457627191844 : Int) * 76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082P05LogY ^ 2) * q11EdgeS005G016082P05LogH1)) = q11EdgeS005G016082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 0 5 q11EdgeS005G016082P05LogH1 q11EdgeS005G016082P05LogH0 q11EdgeS005G016082P05LogH1_exact hBridge32
theorem q11EdgeS005G016082P05LogP0_exact : (q11EdgeS005G016082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P05LogP0 := by
  have hBridge1 : q11EdgeS005G016082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082P05LogP1_exact : (q11EdgeS005G016082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P05LogP1 := by
  have hBridge1 : q11EdgeS005G016082P05LogP1 = N3.frac (129989061387280251601) (22153413477938634488529) := by simp only [q11EdgeS005G016082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge10 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (129989061387280251601 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 1 * 22153413477938634488529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P05LogP0 * (q11EdgeS005G016082P05LogY ^ 2)) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129989061387280251601 : Int) * 22153413477938634488529 = (129989061387280251601 : Int) * 22153413477938634488529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P05LogP0 * (q11EdgeS005G016082P05LogY ^ 2)) = q11EdgeS005G016082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 0 q11EdgeS005G016082P05LogP0 q11EdgeS005G016082P05LogP1 q11EdgeS005G016082P05LogP0_exact hBridge19
theorem q11EdgeS005G016082P05LogP2_exact : (q11EdgeS005G016082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P05LogP2 := by
  have hBridge1 : q11EdgeS005G016082P05LogP2 = N3.frac (16897156080346113648901466602133863063201) (490773728724513145386191735713722097432583841) := by simp only [q11EdgeS005G016082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P05LogP1 = N3.frac (129989061387280251601) (22153413477938634488529) := by simp only [q11EdgeS005G016082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge10 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge9.trans hBridge8
  have hInt11 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (490773728724513145386191735713722097432583841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (129989061387280251601 : Int) * (129989061387280251601 : Int) * (490773728724513145386191735713722097432583841 : Int) = (16897156080346113648901466602133863063201 : Int) * 22153413477938634488529 * 22153413477938634488529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P05LogP1 * (q11EdgeS005G016082P05LogY ^ 2)) = N3.frac (16897156080346113648901466602133863063201) (490773728724513145386191735713722097432583841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (490773728724513145386191735713722097432583841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (490773728724513145386191735713722097432583841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16897156080346113648901466602133863063201 : Int) * 490773728724513145386191735713722097432583841 = (16897156080346113648901466602133863063201 : Int) * 490773728724513145386191735713722097432583841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P05LogP1 * (q11EdgeS005G016082P05LogY ^ 2)) = q11EdgeS005G016082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 1 q11EdgeS005G016082P05LogP1 q11EdgeS005G016082P05LogP2 q11EdgeS005G016082P05LogP1_exact hBridge19
theorem q11EdgeS005G016082P05LogP3_exact : (q11EdgeS005G016082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P05LogP3 := by
  have hBridge1 : q11EdgeS005G016082P05LogP3 = N3.frac (2196445458998566726357795190243341618820382694859563844434801) (10872313336543828683106923959430498423126486245832303594655945259889) := by simp only [q11EdgeS005G016082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P05LogP2 = N3.frac (16897156080346113648901466602133863063201) (490773728724513145386191735713722097432583841) := by simp only [q11EdgeS005G016082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge10 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge9.trans hBridge8
  have hInt11 : (490773728724513145386191735713722097432583841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10872313336543828683106923959430498423126486245832303594655945259889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16897156080346113648901466602133863063201 : Int) * (129989061387280251601 : Int) * (10872313336543828683106923959430498423126486245832303594655945259889 : Int) = (2196445458998566726357795190243341618820382694859563844434801 : Int) * 490773728724513145386191735713722097432583841 * 22153413477938634488529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P05LogP2 * (q11EdgeS005G016082P05LogY ^ 2)) = N3.frac (2196445458998566726357795190243341618820382694859563844434801) (10872313336543828683106923959430498423126486245832303594655945259889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10872313336543828683106923959430498423126486245832303594655945259889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10872313336543828683106923959430498423126486245832303594655945259889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2196445458998566726357795190243341618820382694859563844434801 : Int) * 10872313336543828683106923959430498423126486245832303594655945259889 = (2196445458998566726357795190243341618820382694859563844434801 : Int) * 10872313336543828683106923959430498423126486245832303594655945259889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P05LogP2 * (q11EdgeS005G016082P05LogY ^ 2)) = q11EdgeS005G016082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 2 q11EdgeS005G016082P05LogP2 q11EdgeS005G016082P05LogP3 q11EdgeS005G016082P05LogP2_exact hBridge19
theorem q11EdgeS005G016082P05LogP4_exact : (q11EdgeS005G016082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P05LogP4 := by
  have hBridge1 : q11EdgeS005G016082P05LogP4 = N3.frac (285513883603577639093932598092282178157750476717196677899948152745693554920366401) (240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281) := by simp only [q11EdgeS005G016082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P05LogP3 = N3.frac (2196445458998566726357795190243341618820382694859563844434801) (10872313336543828683106923959430498423126486245832303594655945259889) := by simp only [q11EdgeS005G016082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge10 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge9.trans hBridge8
  have hInt11 : (10872313336543828683106923959430498423126486245832303594655945259889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2196445458998566726357795190243341618820382694859563844434801 : Int) * (129989061387280251601 : Int) * (240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281 : Int) = (285513883603577639093932598092282178157750476717196677899948152745693554920366401 : Int) * 10872313336543828683106923959430498423126486245832303594655945259889 * 22153413477938634488529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P05LogP3 * (q11EdgeS005G016082P05LogY ^ 2)) = N3.frac (285513883603577639093932598092282178157750476717196677899948152745693554920366401) (240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (285513883603577639093932598092282178157750476717196677899948152745693554920366401 : Int) * 240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281 = (285513883603577639093932598092282178157750476717196677899948152745693554920366401 : Int) * 240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P05LogP3 * (q11EdgeS005G016082P05LogY ^ 2)) = q11EdgeS005G016082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 3 q11EdgeS005G016082P05LogP3 q11EdgeS005G016082P05LogP4 q11EdgeS005G016082P05LogP3_exact hBridge19
theorem q11EdgeS005G016082P05LogP5_exact : (q11EdgeS005G016082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P05LogP5 := by
  have hBridge1 : q11EdgeS005G016082P05LogP5 = N3.frac (37113681742666242223989365835341941947475348913992670003747334264590553898057737160743072298386858001) (5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649) := by simp only [q11EdgeS005G016082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P05LogP4 = N3.frac (285513883603577639093932598092282178157750476717196677899948152745693554920366401) (240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281) := by simp only [q11EdgeS005G016082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge10 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge9.trans hBridge8
  have hInt11 : (240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (285513883603577639093932598092282178157750476717196677899948152745693554920366401 : Int) * (129989061387280251601 : Int) * (5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649 : Int) = (37113681742666242223989365835341941947475348913992670003747334264590553898057737160743072298386858001 : Int) * 240858852806162019217293933555421272204996090307591359978236320541074971440797933494313281 * 22153413477938634488529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P05LogP4 * (q11EdgeS005G016082P05LogY ^ 2)) = N3.frac (37113681742666242223989365835341941947475348913992670003747334264590553898057737160743072298386858001) (5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37113681742666242223989365835341941947475348913992670003747334264590553898057737160743072298386858001 : Int) * 5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649 = (37113681742666242223989365835341941947475348913992670003747334264590553898057737160743072298386858001 : Int) * 5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P05LogP4 * (q11EdgeS005G016082P05LogY ^ 2)) = q11EdgeS005G016082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 4 q11EdgeS005G016082P05LogP4 q11EdgeS005G016082P05LogP5 q11EdgeS005G016082P05LogP4_exact hBridge19
theorem q11EdgeS005G016082P05LogP6_exact : (q11EdgeS005G016082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P05LogP6 := by
  have hBridge1 : q11EdgeS005G016082P05LogP6 = N3.frac (4824372654355424466234151763997391046328492741263465988826325810828284877502092996197549783159723906127322774059139909601) (118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321) := by simp only [q11EdgeS005G016082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082P05LogP5 = N3.frac (37113681742666242223989365835341941947475348913992670003747334264590553898057737160743072298386858001) (5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649) := by simp only [q11EdgeS005G016082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge10 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge9.trans hBridge8
  have hInt11 : (5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (37113681742666242223989365835341941947475348913992670003747334264590553898057737160743072298386858001 : Int) * (129989061387280251601 : Int) * (118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321 : Int) = (4824372654355424466234151763997391046328492741263465988826325810828284877502092996197549783159723906127322774059139909601 : Int) * 5335845756036867371285326002384542698312893250063766498814929640624653573686525849860846192674562941241526853649 * 22153413477938634488529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082P05LogP5 * (q11EdgeS005G016082P05LogY ^ 2)) = N3.frac (4824372654355424466234151763997391046328492741263465988826325810828284877502092996197549783159723906127322774059139909601) (118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4824372654355424466234151763997391046328492741263465988826325810828284877502092996197549783159723906127322774059139909601 : Int) * 118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321 = (4824372654355424466234151763997391046328492741263465988826325810828284877502092996197549783159723906127322774059139909601 : Int) * 118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082P05LogP5 * (q11EdgeS005G016082P05LogY ^ 2)) = q11EdgeS005G016082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05LogY ^ 2) 5 q11EdgeS005G016082P05LogP5 q11EdgeS005G016082P05LogP6 q11EdgeS005G016082P05LogP5_exact hBridge19
def q11EdgeS005G016082P05LogPositive : QI := ⟨((168777480797 : Rat) / 1099511627776), ((168777480799 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P05LogPositive_exact : logPos q11EdgeS005G016082P05LogArgument q11EdgeS005G016082P05LogK = q11EdgeS005G016082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082P05LogArgument q11EdgeS005G016082P05LogK q11EdgeS005G016082P05LogDown q11EdgeS005G016082P05LogUp q11EdgeS005G016082P05LogY q11EdgeS005G016082P05LogH0 q11EdgeS005G016082P05LogP6 q11EdgeS005G016082P05LogPositive
    q11EdgeS005G016082P05LogDown_exact q11EdgeS005G016082P05LogUp_exact q11EdgeS005G016082P05LogY_exact q11EdgeS005G016082P05LogH0_exact q11EdgeS005G016082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P05LogDown = N3.frac (80120751287) (68719476736) := by simp only [q11EdgeS005G016082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P05LogUp = N3.frac (1281932020593) (1099511627776) := by simp only [q11EdgeS005G016082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P05LogY = N3.frac (11401274551) (148840228023) := by simp only [q11EdgeS005G016082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082P05LogH0 = N3.frac (76234548585443623163025056651981465434918786075771137738269773687969118698981558624969788857317390599457627191844) (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995) := by simp only [q11EdgeS005G016082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P05LogP6 = N3.frac (4824372654355424466234151763997391046328492741263465988826325810828284877502092996197549783159723906127322774059139909601) (118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321) := by simp only [q11EdgeS005G016082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (80120751287 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (148840228023 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 148840228023 ≤ (11401274551 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11401274551 : Int) * (76234548585443623163025056651981465434918786075771137738269773687969118698981558624969788857317390599457627191844 : Int) * (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 : Int) = (869171018694191429813831702581569545586825702437502630395650869521171727896596673969182606842776135571322879305216591962044 : Int) * 148840228023 * 76085208002747923627587055959927738475943107454612966742361033764462652809974535266534288302952101199184734764995 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0) = N3.frac (869171018694191429813831702581569545586825702437502630395650869521171727896596673969182606842776135571322879305216591962044) (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (869171018694191429813831702581569545586825702437502630395650869521171727896596673969182606842776135571322879305216591962044 : Int) * (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 : Int) = (1738342037388382859627663405163139091173651404875005260791301739042343455793193347938365213685552271142645758610433183924088 : Int) * 1 * 11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) = N3.frac (1738342037388382859627663405163139091173651404875005260791301739042343455793193347938365213685552271142645758610433183924088) (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (17593986198304000277990037993184328021708043786509951896740528279428494266832597601089396089808751418134313728301381536541166229220842078591911383 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11401274551 : Int) * (4824372654355424466234151763997391046328492741263465988826325810828284877502092996197549783159723906127322774059139909601 : Int) * (17593986198304000277990037993184328021708043786509951896740528279428494266832597601089396089808751418134313728301381536541166229220842078591911383 : Int) = (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151 : Int) * 148840228023 * 118207197287988800583981204192678073062858033958831459971207546793671403745620137822821212823483873749469025484586021666102847752292321 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) = N3.frac (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151) (17593986198304000277990037993184328021708043786509951896740528279428494266832597601089396089808751418134313728301381536541166229220842078591911383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (148840228023 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (11401274551 : Int) * (11401274551 : Int) * (22153413477938634488529 : Int) = (129989061387280251601 : Int) * 148840228023 * 148840228023 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) = N3.frac (129989061387280251601) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082P05LogY ^ 2) = (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogY) := pow_two q11EdgeS005G016082P05LogY
  have hBridge38 : (q11EdgeS005G016082P05LogY ^ 2) = N3.frac (129989061387280251601) (22153413477938634488529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 22153413477938634488529 - (129989061387280251601 : Int) * 1) * (22153413477938634488529 : Int) = (22023424416551354236928 : Int) * 1 * 22153413477938634488529 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2)) = N3.frac (22023424416551354236928) (22153413477938634488529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17593986198304000277990037993184328021708043786509951896740528279428494266832597601089396089808751418134313728301381536541166229220842078591911383 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (22153413477938634488529 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (17490750380751286638842314420631803444051406733103318563779735990939604671620182137942455875828289776825189878072685019060226195825698618271072256 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22023424416551354236928 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151 : Int) * 22153413477938634488529 * (17490750380751286638842314420631803444051406733103318563779735990939604671620182137942455875828289776825189878072685019060226195825698618271072256 : Int) = (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151 : Int) * 17593986198304000277990037993184328021708043786509951896740528279428494266832597601089396089808751418134313728301381536541166229220842078591911383 * (22023424416551354236928 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))) = N3.frac (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151) (17490750380751286638842314420631803444051406733103318563779735990939604671620182137942455875828289776825189878072685019060226195825698618271072256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (17490750380751286638842314420631803444051406733103318563779735990939604671620182137942455875828289776825189878072685019060226195825698618271072256 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151 : Int) * (8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128 : Int) = (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151 : Int) * 1 * 17490750380751286638842314420631803444051406733103318563779735990939604671620182137942455875828289776825189878072685019060226195825698618271072256 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2)))) = N3.frac (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151) (8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G016082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G016082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G016082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1281932020593 : Int) * 68719476736 - (80120751287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082P05LogUp - q11EdgeS005G016082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1281932020592 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (80120751287 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1281932020592 : Int) = (1 : Int) * 1099511627776 * (80120751287 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082P05LogUp - q11EdgeS005G016082P05LogDown) / q11EdgeS005G016082P05LogDown) = N3.frac (1) (1281932020592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1738342037388382859627663405163139091173651404875005260791301739042343455793193347938365213685552271142645758610433183924088 : Int) * 8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128 - (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151 : Int) * 11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885) * (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) = (516837300352227489066912986896054151948175295725176665147421429893021428293554197855075540984090213304093902685700997930776454586901332020979644329 : Int) * 11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 * 8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) = N3.frac (516837300352227489066912986896054151948175295725176665147421429893021428293554197855075540984090213304093902685700997930776454586901332020979644329) (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((516837300352227489066912986896054151948175295725176665147421429893021428293554197855075540984090213304093902685700997930776454586901332020979644329 : Int) * 1 + (0 : Int) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280) * (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) = (516837300352227489066912986896054151948175295725176665147421429893021428293554197855075540984090213304093902685700997930776454586901332020979644329 : Int) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) + ((q11EdgeS005G016082P05LogK : Rat) * L2.lo)) = N3.frac (516837300352227489066912986896054151948175295725176665147421429893021428293554197855075540984090213304093902685700997930776454586901332020979644329) (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1738342037388382859627663405163139091173651404875005260791301739042343455793193347938365213685552271142645758610433183924088 : Int) * 8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128 + (55003997168642820275678193313935212566900306277155382364459638825830964604842765326782464111294528539115758109643194820282321864151 : Int) * 11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885) * (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) = (516837300352269842144732841867666424157027025838853178383254839537442062215450087697821269913391835801459599472676117064520879846912949408815040599 : Int) * 11324539708306385363319846742358905745362082613519785093145531758892623318304091517894418551959412446533627664122631118454885 * 8745375190375643319421157210315901722025703366551659281889867995469802335810091068971227937914144888412594939036342509530113097912849309135536128 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) = N3.frac (516837300352269842144732841867666424157027025838853178383254839537442062215450087697821269913391835801459599472676117064520879846912949408815040599) (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1281932020592 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((516837300352269842144732841867666424157027025838853178383254839537442062215450087697821269913391835801459599472676117064520879846912949408815040599 : Int) * 1281932020592 + (1 : Int) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280) * (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) = (516837300354896322639962024320571742423319862294669717402444794496338514339790639111520475761018602230386072544246930151129848799023673597642852439 : Int) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 * 1281932020592 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) + ((q11EdgeS005G016082P05LogUp - q11EdgeS005G016082P05LogDown) / q11EdgeS005G016082P05LogDown)) = N3.frac (516837300354896322639962024320571742423319862294669717402444794496338514339790639111520475761018602230386072544246930151129848799023673597642852439) (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((516837300354896322639962024320571742423319862294669717402444794496338514339790639111520475761018602230386072544246930151129848799023673597642852439 : Int) * 1 + (0 : Int) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280) * (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Int) = (516837300354896322639962024320571742423319862294669717402444794496338514339790639111520475761018602230386072544246930151129848799023673597642852439 : Int) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) + ((q11EdgeS005G016082P05LogUp - q11EdgeS005G016082P05LogDown) / q11EdgeS005G016082P05LogDown)) + ((q11EdgeS005G016082P05LogK : Rat) * L2.hi)) = N3.frac (516837300354896322639962024320571742423319862294669717402444794496338514339790639111520475761018602230386072544246930151129848799023673597642852439) (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Nat) := by decide +kernel
  have hInt113 : (168777480797 : Int) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 ≤ (516837300352227489066912986896054151948175295725176665147421429893021428293554197855075540984090213304093902685700997930776454586901332020979644329 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (516837300352227489066912986896054151948175295725176665147421429893021428293554197855075540984090213304093902685700997930776454586901332020979644329 : Int) * 1099511627776 < ((168777480797 : Int)+1) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) + ((q11EdgeS005G016082P05LogK : Rat) * L2.lo))) = N3.frac (168777480797) 1099511627776 := root129_rdn_cert (168777480797 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 : Nat) := by decide +kernel
  have hInt117 : ((168777480799 : Int)-1) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 < (516837300354896322639962024320571742423319862294669717402444794496338514339790639111520475761018602230386072544246930151129848799023673597642852439 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (516837300354896322639962024320571742423319862294669717402444794496338514339790639111520475761018602230386072544246930151129848799023673597642852439 : Int) * 1099511627776 ≤ (168777480799 : Int) * 3366969448294622677977145525971622162979895796122388823527599178255873899286885061553922756096945782038849051528991866169093542696446984017181409280 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) + ((q11EdgeS005G016082P05LogUp - q11EdgeS005G016082P05LogDown) / q11EdgeS005G016082P05LogDown)) + ((q11EdgeS005G016082P05LogK : Rat) * L2.hi))) = N3.frac (168777480799) 1099511627776 := root129_rup_cert (168777480799 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082P05LogPositive.lo = N3.frac (168777480797) (1099511627776) := by simp only [q11EdgeS005G016082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082P05LogPositive.hi = N3.frac (168777480799) (1099511627776) := by simp only [q11EdgeS005G016082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (168777480797 : Int) * 1099511627776 = (168777480797 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) + ((q11EdgeS005G016082P05LogK : Rat) * L2.lo))) = q11EdgeS005G016082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (168777480799 : Int) * 1099511627776 = (168777480799 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082P05LogY * q11EdgeS005G016082P05LogP6) / ((1 : Rat) - (q11EdgeS005G016082P05LogY ^ 2))))) + ((q11EdgeS005G016082P05LogUp - q11EdgeS005G016082P05LogDown) / q11EdgeS005G016082P05LogDown)) + ((q11EdgeS005G016082P05LogK : Rat) * L2.hi))) = q11EdgeS005G016082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082P05LogValue : QI := ⟨((168777480797 : Rat) / 1099511627776), ((168777480799 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G016082P05LogValue_exact : logI q11EdgeS005G016082P05LogArgument = q11EdgeS005G016082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082P05LogArgument q11EdgeS005G016082P05LogK q11EdgeS005G016082P05LogPositive q11EdgeS005G016082P05LogValue q11EdgeS005G016082P05LogK_exact q11EdgeS005G016082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P05LogArgument = N3.frac (8239931309063051327452683273394311896329) (7067379658871366388646303622184006250000) := by simp only [q11EdgeS005G016082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7067379658871366388646303622184006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7067379658871366388646303622184006250000 < (8239931309063051327452683273394311896329 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P05LogPositive.lo = N3.frac (168777480797) (1099511627776) := by simp only [q11EdgeS005G016082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082P05LogPositive.hi = N3.frac (168777480799) (1099511627776) := by simp only [q11EdgeS005G016082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082P05LogValue.lo = N3.frac (168777480797) (1099511627776) := by simp only [q11EdgeS005G016082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082P05LogValue.hi = N3.frac (168777480799) (1099511627776) := by simp only [q11EdgeS005G016082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (168777480797 : Int) * 1099511627776 = (168777480797 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082P05LogPositive.lo = q11EdgeS005G016082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (168777480799 : Int) * 1099511627776 = (168777480799 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082P05LogPositive.hi = q11EdgeS005G016082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082P05AtanMagnitude : Rat := ((22271215037307752323 : Rat) / 87999569827500000000)
def q11EdgeS005G016082P05AtanReduced : Rat := ((22271215037307752323 : Rat) / 87999569827500000000)
def q11EdgeS005G016082P05AtanRatio : Rat := ((1085290321731009292 : Rat) / 374269494347307752323)
def q11EdgeS005G016082P05AtanDown : Rat := ((1594157881 : Rat) / 549755813888)
def q11EdgeS005G016082P05AtanUp : Rat := ((3188315763 : Rat) / 1099511627776)
def q11EdgeS005G016082P05AtanIndex : Nat := 1
theorem q11EdgeS005G016082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082P05AtanArgument = q11EdgeS005G016082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082P05AtanArgument = N3.frac (-22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-22271215037307752323 : Int) * 1 < (0 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G016082P05AtanArgument) = N3.frac (22271215037307752323) (87999569827500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-22271215037307752323) (87999569827500000000))
  have hBridge8 : q11EdgeS005G016082P05AtanMagnitude = N3.frac (22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (22271215037307752323 : Int) * 87999569827500000000 = (22271215037307752323 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G016082P05AtanArgument) = q11EdgeS005G016082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G016082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082P05AtanMagnitude = q11EdgeS005G016082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G016082P05AtanMagnitude = N3.frac (22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (22271215037307752323 : Int) * 1 ≤ (1 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G016082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082P05AtanReduced = N3.frac (22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (22271215037307752323 : Int) * 87999569827500000000 = (22271215037307752323 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082P05AtanMagnitude = q11EdgeS005G016082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082P05AtanIndex_exact : atIdx q11EdgeS005G016082P05AtanReduced = q11EdgeS005G016082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G016082P05AtanReduced = N3.frac (22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 87999569827500000000 ≤ (22271215037307752323 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (22271215037307752323 : Int) * 8 < (3 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G016082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G016082P05AtanIndex]
theorem q11EdgeS005G016082P05AtanRatio_exact : (q11EdgeS005G016082P05AtanReduced - (q11EdgeS005G016082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082P05AtanReduced * ((q11EdgeS005G016082P05AtanIndex : Rat) / 4)) = q11EdgeS005G016082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G016082P05AtanReduced = N3.frac (22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G016082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G016082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((22271215037307752323 : Int) * 4 - (1 : Int) * 87999569827500000000) * (87999569827500000000 : Int) = (271322580432752323 : Int) * 87999569827500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082P05AtanReduced - ((q11EdgeS005G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (271322580432752323) (87999569827500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (22271215037307752323 : Int) * (1 : Int) * (351998279310000000000 : Int) = (22271215037307752323 : Int) * 87999569827500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082P05AtanReduced * ((q11EdgeS005G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (22271215037307752323) (351998279310000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 351998279310000000000 + (22271215037307752323 : Int) * 1) * (351998279310000000000 : Int) = (374269494347307752323 : Int) * 1 * 351998279310000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082P05AtanReduced * ((q11EdgeS005G016082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (374269494347307752323) (351998279310000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (87999569827500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (351998279310000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (374269494347307752323 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (374269494347307752323 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (271322580432752323 : Int) * 351998279310000000000 * (374269494347307752323 : Int) = (1085290321731009292 : Int) * 87999569827500000000 * (374269494347307752323 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082P05AtanReduced - ((q11EdgeS005G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P05AtanReduced * ((q11EdgeS005G016082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1085290321731009292) (374269494347307752323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082P05AtanRatio = N3.frac (1085290321731009292) (374269494347307752323) := by simp only [q11EdgeS005G016082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (374269494347307752323 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (374269494347307752323 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1085290321731009292 : Int) * 374269494347307752323 = (1085290321731009292 : Int) * 374269494347307752323 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082P05AtanReduced - ((q11EdgeS005G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082P05AtanReduced * ((q11EdgeS005G016082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082P05AtanDown_exact : rdn q11EdgeS005G016082P05AtanRatio = q11EdgeS005G016082P05AtanDown := by
  have hBridge1 : q11EdgeS005G016082P05AtanRatio = N3.frac (1085290321731009292) (374269494347307752323) := by simp only [q11EdgeS005G016082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (374269494347307752323 : Nat) := by decide +kernel
  have hInt3 : (3188315762 : Int) * 374269494347307752323 ≤ (1085290321731009292 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1085290321731009292 : Int) * 1099511627776 < ((3188315762 : Int)+1) * 374269494347307752323 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082P05AtanRatio) = N3.frac (3188315762) 1099511627776 := root129_rdn_cert (3188315762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3188315762 : Int) * 549755813888 = (1594157881 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082P05AtanRatio) = q11EdgeS005G016082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082P05AtanUp_exact : rup q11EdgeS005G016082P05AtanRatio = q11EdgeS005G016082P05AtanUp := by
  have hBridge1 : q11EdgeS005G016082P05AtanRatio = N3.frac (1085290321731009292) (374269494347307752323) := by simp only [q11EdgeS005G016082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (374269494347307752323 : Nat) := by decide +kernel
  have hInt3 : ((3188315763 : Int)-1) * 374269494347307752323 < (1085290321731009292 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1085290321731009292 : Int) * 1099511627776 ≤ (3188315763 : Int) * 374269494347307752323 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082P05AtanRatio) = N3.frac (3188315763) 1099511627776 := root129_rup_cert (3188315763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082P05AtanUp = N3.frac (3188315763) (1099511627776) := by simp only [q11EdgeS005G016082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (3188315763 : Int) * 1099511627776 = (3188315763 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082P05AtanRatio) = q11EdgeS005G016082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082P05AtanH0 : Rat := ((8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G016082P05AtanH1 : Rat := ((9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G016082P05AtanH2 : Rat := ((19131525966870426257935479804922216396136948867653855784339099069965789717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G016082P05AtanH3 : Rat := ((9042982239794786844582200485247400053647991306719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G016082P05AtanH4 : Rat := ((3324523131886084240750535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G016082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082P05AtanP1 : Rat := ((2541339349554410161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G016082P05AtanP2 : Rat := ((6458405689593632516576821004620045921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G016082P05AtanP3 : Rat := ((16413000514350383872393491828460823995263826831889003281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G016082P05AtanP4 : Rat := ((41711004051375403965822654728282929384096502577608413509739106312148738241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G016082P05AtanP5 : Rat := ((106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G016082P05AtanP6 : Rat := ((269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G016082P05AtanH6_exact : hsum (-q11EdgeS005G016082P05AtanDown ^ 2) 6 0 = q11EdgeS005G016082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge8 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (-2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082P05AtanH5_exact : hsum (-q11EdgeS005G016082P05AtanDown ^ 2) 5 1 = q11EdgeS005G016082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge8 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (-2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2541339349554410161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH6)) = q11EdgeS005G016082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P05AtanDown ^ 2) 5 0 q11EdgeS005G016082P05AtanH6 q11EdgeS005G016082P05AtanH5 q11EdgeS005G016082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_281355057ceabe70 : q11EdgeS005G016082P05AtanH4 = N3.frac (3324523131886084240750535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanH4_exact : hsum (-q11EdgeS005G016082P05AtanDown ^ 2) 4 2 = q11EdgeS005G016082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge8 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (-2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P05AtanH4 = N3.frac (3324523131886084240750535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_281355057ceabe70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2541339349554410161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2541339349554410161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH5) = N3.frac (-2541339349554410161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2541339349554410161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324523131886084240750535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH5)) = N3.frac (3324523131886084240750535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324523131886084240750535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324523131886084240750535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH5)) = q11EdgeS005G016082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P05AtanDown ^ 2) 4 1 q11EdgeS005G016082P05AtanH5 q11EdgeS005G016082P05AtanH4 q11EdgeS005G016082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_223356211d1761ba : q11EdgeS005G016082P05AtanH3 = N3.frac (9042982239794786844582200485247400053647991306719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanH3_exact : hsum (-q11EdgeS005G016082P05AtanDown ^ 2) 3 3 = q11EdgeS005G016082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge8 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (-2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P05AtanH3 = N3.frac (9042982239794786844582200485247400053647991306719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_223356211d1761ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P05AtanH4 = N3.frac (3324523131886084240750535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_281355057ceabe70
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2541339349554410161 : Int) * (3324523131886084240750535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8448741453565971871345312085875781870186135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH4) = N3.frac (-8448741453565971871345312085875781870186135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8448741453565971871345312085875781870186135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042982239794786844582200485247400053647991306719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH4)) = N3.frac (9042982239794786844582200485247400053647991306719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042982239794786844582200485247400053647991306719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042982239794786844582200485247400053647991306719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH4)) = q11EdgeS005G016082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P05AtanDown ^ 2) 3 2 q11EdgeS005G016082P05AtanH4 q11EdgeS005G016082P05AtanH3 q11EdgeS005G016082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_58869569a27cdf31 : q11EdgeS005G016082P05AtanH2 = N3.frac (19131525966870426257935479804922216396136948867653855784339099069965789717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanH2_exact : hsum (-q11EdgeS005G016082P05AtanDown ^ 2) 2 4 = q11EdgeS005G016082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge8 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (-2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P05AtanH2 = N3.frac (19131525966870426257935479804922216396136948867653855784339099069965789717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_58869569a27cdf31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P05AtanH3 = N3.frac (9042982239794786844582200485247400053647991306719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_223356211d1761ba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2541339349554410161 : Int) * (9042982239794786844582200485247400053647991306719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-22981286603312166732689061939631611505040640491149314283615681171759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH3) = N3.frac (-22981286603312166732689061939631611505040640491149314283615681171759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-22981286603312166732689061939631611505040640491149314283615681171759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131525966870426257935479804922216396136948867653855784339099069965789717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH3)) = N3.frac (19131525966870426257935479804922216396136948867653855784339099069965789717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131525966870426257935479804922216396136948867653855784339099069965789717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131525966870426257935479804922216396136948867653855784339099069965789717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH3)) = q11EdgeS005G016082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P05AtanDown ^ 2) 2 3 q11EdgeS005G016082P05AtanH3 q11EdgeS005G016082P05AtanH2 q11EdgeS005G016082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_937fb74e21d23754 : q11EdgeS005G016082P05AtanH1 = N3.frac (9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanH1_exact : hsum (-q11EdgeS005G016082P05AtanDown ^ 2) 1 5 = q11EdgeS005G016082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge8 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (-2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P05AtanH1 = N3.frac (9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_937fb74e21d23754
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P05AtanH2 = N3.frac (19131525966870426257935479804922216396136948867653855784339099069965789717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_58869569a27cdf31
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2541339349554410161 : Int) * (19131525966870426257935479804922216396136948867653855784339099069965789717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-48619699756629797025162572019244309298054974334828862616076952303379586685646357974494114437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH2) = N3.frac (-48619699756629797025162572019244309298054974334828862616076952303379586685646357974494114437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-48619699756629797025162572019244309298054974334828862616076952303379586685646357974494114437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH2)) = N3.frac (9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH2)) = q11EdgeS005G016082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P05AtanDown ^ 2) 1 4 q11EdgeS005G016082P05AtanH2 q11EdgeS005G016082P05AtanH1 q11EdgeS005G016082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_331e7d1ff3e0435d : q11EdgeS005G016082P05AtanH0 = N3.frac (8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanH0_exact : hsum (-q11EdgeS005G016082P05AtanDown ^ 2) 0 6 = q11EdgeS005G016082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge8 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (-2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082P05AtanH0 = N3.frac (8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_331e7d1ff3e0435d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082P05AtanH1 = N3.frac (9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_937fb74e21d23754
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2541339349554410161 : Int) * (9636924140021536906008639175810139710245872739251969660546888052089352023837688710190936484056443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-24490694525707526110709596090956928511687101719297354979056174985343547515099338350342813025777189169742113496717323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH1) = N3.frac (-24490694525707526110709596090956928511687101719297354979056174985343547515099338350342813025777189169742113496717323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-24490694525707526110709596090956928511687101719297354979056174985343547515099338350342813025777189169742113496717323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH1)) = N3.frac (8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082P05AtanDown ^ 2)) * q11EdgeS005G016082P05AtanH1)) = q11EdgeS005G016082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082P05AtanDown ^ 2) 0 5 q11EdgeS005G016082P05AtanH1 q11EdgeS005G016082P05AtanH0 q11EdgeS005G016082P05AtanH1_exact hBridge33
theorem q11EdgeS005G016082P05AtanP0_exact : (q11EdgeS005G016082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G016082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b726798512d7c43 : q11EdgeS005G016082P05AtanP1 = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanP1_exact : (q11EdgeS005G016082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G016082P05AtanP1 = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b726798512d7c43
  have hBridge2 : q11EdgeS005G016082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge10 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2541339349554410161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P05AtanP0 * (q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2541339349554410161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2541339349554410161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P05AtanP0 * (q11EdgeS005G016082P05AtanDown ^ 2)) = q11EdgeS005G016082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05AtanDown ^ 2) 0 q11EdgeS005G016082P05AtanP0 q11EdgeS005G016082P05AtanP1 q11EdgeS005G016082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_206c9e8bf6aec896 : q11EdgeS005G016082P05AtanP2 = N3.frac (6458405689593632516576821004620045921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanP2_exact : (q11EdgeS005G016082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G016082P05AtanP2 = N3.frac (6458405689593632516576821004620045921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_206c9e8bf6aec896
  have hBridge2 : q11EdgeS005G016082P05AtanP1 = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1b726798512d7c43
  have hBridge3 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge10 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2541339349554410161 : Int) * (2541339349554410161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6458405689593632516576821004620045921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P05AtanP1 * (q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (6458405689593632516576821004620045921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6458405689593632516576821004620045921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6458405689593632516576821004620045921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P05AtanP1 * (q11EdgeS005G016082P05AtanDown ^ 2)) = q11EdgeS005G016082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05AtanDown ^ 2) 1 q11EdgeS005G016082P05AtanP1 q11EdgeS005G016082P05AtanP2 q11EdgeS005G016082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_23ea7f1f0afc468c : q11EdgeS005G016082P05AtanP3 = N3.frac (16413000514350383872393491828460823995263826831889003281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanP3_exact : (q11EdgeS005G016082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G016082P05AtanP3 = N3.frac (16413000514350383872393491828460823995263826831889003281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_23ea7f1f0afc468c
  have hBridge2 : q11EdgeS005G016082P05AtanP2 = N3.frac (6458405689593632516576821004620045921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_206c9e8bf6aec896
  have hBridge3 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge10 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6458405689593632516576821004620045921 : Int) * (2541339349554410161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (16413000514350383872393491828460823995263826831889003281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P05AtanP2 * (q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (16413000514350383872393491828460823995263826831889003281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16413000514350383872393491828460823995263826831889003281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (16413000514350383872393491828460823995263826831889003281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P05AtanP2 * (q11EdgeS005G016082P05AtanDown ^ 2)) = q11EdgeS005G016082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05AtanDown ^ 2) 2 q11EdgeS005G016082P05AtanP2 q11EdgeS005G016082P05AtanP3 q11EdgeS005G016082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_91824b1b39967469 : q11EdgeS005G016082P05AtanP4 = N3.frac (41711004051375403965822654728282929384096502577608413509739106312148738241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanP4_exact : (q11EdgeS005G016082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G016082P05AtanP4 = N3.frac (41711004051375403965822654728282929384096502577608413509739106312148738241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91824b1b39967469
  have hBridge2 : q11EdgeS005G016082P05AtanP3 = N3.frac (16413000514350383872393491828460823995263826831889003281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_23ea7f1f0afc468c
  have hBridge3 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge10 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16413000514350383872393491828460823995263826831889003281 : Int) * (2541339349554410161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (41711004051375403965822654728282929384096502577608413509739106312148738241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P05AtanP3 * (q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (41711004051375403965822654728282929384096502577608413509739106312148738241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41711004051375403965822654728282929384096502577608413509739106312148738241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (41711004051375403965822654728282929384096502577608413509739106312148738241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P05AtanP3 * (q11EdgeS005G016082P05AtanDown ^ 2)) = q11EdgeS005G016082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05AtanDown ^ 2) 3 q11EdgeS005G016082P05AtanP3 q11EdgeS005G016082P05AtanP4 q11EdgeS005G016082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8de3f3ff59c28f96 : q11EdgeS005G016082P05AtanP5 = N3.frac (106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanP5_exact : (q11EdgeS005G016082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G016082P05AtanP5 = N3.frac (106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8de3f3ff59c28f96
  have hBridge2 : q11EdgeS005G016082P05AtanP4 = N3.frac (41711004051375403965822654728282929384096502577608413509739106312148738241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91824b1b39967469
  have hBridge3 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge10 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41711004051375403965822654728282929384096502577608413509739106312148738241 : Int) * (2541339349554410161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P05AtanP4 * (q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P05AtanP4 * (q11EdgeS005G016082P05AtanDown ^ 2)) = q11EdgeS005G016082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05AtanDown ^ 2) 4 q11EdgeS005G016082P05AtanP4 q11EdgeS005G016082P05AtanP5 q11EdgeS005G016082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_811dd16f658dc42a : q11EdgeS005G016082P05AtanP6 = N3.frac (269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanP6_exact : (q11EdgeS005G016082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G016082P05AtanP6 = N3.frac (269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_811dd16f658dc42a
  have hBridge2 : q11EdgeS005G016082P05AtanP5 = N3.frac (106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8de3f3ff59c28f96
  have hBridge3 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1594157881 : Int) * (1594157881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2541339349554410161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082P05AtanDown ^ 2) = (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanDown) := pow_two q11EdgeS005G016082P05AtanDown
  have hBridge10 : (q11EdgeS005G016082P05AtanDown ^ 2) = N3.frac (2541339349554410161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106001815905183736140710453600758088154147526947144760399351981124046898231068843333139666801 : Int) * (2541339349554410161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082P05AtanP5 * (q11EdgeS005G016082P05AtanDown ^ 2)) = N3.frac (269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082P05AtanP5 * (q11EdgeS005G016082P05AtanDown ^ 2)) = q11EdgeS005G016082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082P05AtanDown ^ 2) 5 q11EdgeS005G016082P05AtanP5 q11EdgeS005G016082P05AtanP6 q11EdgeS005G016082P05AtanP5_exact hBridge19
def q11EdgeS005G016082P05AtanSeries : QI := ⟨((54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519 : Rat) / (45045 * 2 ^ 507)), ((54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G016082P05AtanShifted : QI := ⟨((446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G016082P05AtanPositive : QI := ⟨((446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G016082P05AtanValue : QI := ⟨((-68136298873 : Rat) / 274877906944), ((-136272597745 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c197072c92a1b066 : q11EdgeS005G016082P05AtanSeries.lo = N3.frac (54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89234888eff13a9b : q11EdgeS005G016082P05AtanSeries.hi = N3.frac (54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanSeries_exact : atser q11EdgeS005G016082P05AtanRatio = q11EdgeS005G016082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082P05AtanRatio q11EdgeS005G016082P05AtanDown q11EdgeS005G016082P05AtanUp q11EdgeS005G016082P05AtanH0 q11EdgeS005G016082P05AtanP6 q11EdgeS005G016082P05AtanSeries
    q11EdgeS005G016082P05AtanDown_exact q11EdgeS005G016082P05AtanUp_exact q11EdgeS005G016082P05AtanH0_exact q11EdgeS005G016082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P05AtanDown = N3.frac (1594157881) (549755813888) := by simp only [q11EdgeS005G016082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082P05AtanUp = N3.frac (3188315763) (1099511627776) := by simp only [q11EdgeS005G016082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082P05AtanH0 = N3.frac (8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_331e7d1ff3e0435d
  have hBridge7 : q11EdgeS005G016082P05AtanP6 = N3.frac (269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_811dd16f658dc42a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (1594157881 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1594157881 : Int) * (8737764403417914002588889223011756840485971293516698155729234489150545916499706325848877341870253115316108081016942798837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (13929375986029930943807332157900158722916371007499408570053924462976351768240374773537541829544795283245975503600945857292201184397 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanH0) = N3.frac (13929375986029930943807332157900158722916371007499408570053924462976351768240374773537541829544795283245975503600945857292201184397) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1594157881 : Int) * (269386585884065965551506152439598066891325209157409946034568508834956788746665547710261643588539991855628764961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (429444748922767111307808044331572634807171252712258435018792086793664493074948995353495103698684149300326409872874807641 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanP6) = N3.frac (429444748922767111307808044331572634807171252712258435018792086793664493074948995353495103698684149300326409872874807641) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (429444748922767111307808044331572634807171252712258435018792086793664493074948995353495103698684149300326409872874807641 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (429444748922767111307808044331572634807171252712258435018792086793664493074948995353495103698684149300326409872874807641 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanP6) / (13 : Rat)) = N3.frac (429444748922767111307808044331572634807171252712258435018792086793664493074948995353495103698684149300326409872874807641) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((13929375986029930943807332157900158722916371007499408570053924462976351768240374773537541829544795283245975503600945857292201184397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (429444748922767111307808044331572634807171252712258435018792086793664493074948995353495103698684149300326409872874807641 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanH0) - ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanP6) / (13 : Rat))) = N3.frac (54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((13929375986029930943807332157900158722916371007499408570053924462976351768240374773537541829544795283245975503600945857292201184397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (429444748922767111307808044331572634807171252712258435018792086793664493074948995353495103698684149300326409872874807641 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (54728642412052594996469306311018613669098608880360114936095878941626193867447784775711109828146516849645251664113095128332596586977713036037473111638367649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanH0) + ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanP6) / (13 : Rat))) = N3.frac (54728642412052594996469306311018613669098608880360114936095878941626193867447784775711109828146516849645251664113095128332596586977713036037473111638367649) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((3188315763 : Int) * 549755813888 - (1594157881 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082P05AtanUp - q11EdgeS005G016082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((54728642412052594996469306311018613669098608880360114936095878941626193867447784775711109828146516849645251664113095128332596586977713036037473111638367649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanH0) + ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P05AtanUp - q11EdgeS005G016082P05AtanDown)) = N3.frac (54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082P05AtanSeries.lo = N3.frac (54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c197072c92a1b066
  have hBridge52 : q11EdgeS005G016082P05AtanSeries.hi = N3.frac (54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89234888eff13a9b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanH0) - ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanP6) / (13 : Rat))) = q11EdgeS005G016082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanH0) + ((q11EdgeS005G016082P05AtanDown * q11EdgeS005G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G016082P05AtanUp - q11EdgeS005G016082P05AtanDown)) = q11EdgeS005G016082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_977c5d698a4476cc : q11EdgeS005G016082P05AtanShifted.lo = N3.frac (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5199e68d1dbcca0b : q11EdgeS005G016082P05AtanShifted.hi = N3.frac (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanShifted_exact : atanS q11EdgeS005G016082P05AtanReduced = q11EdgeS005G016082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082P05AtanReduced q11EdgeS005G016082P05AtanRatio q11EdgeS005G016082P05AtanIndex q11EdgeS005G016082P05AtanSeries q11EdgeS005G016082P05AtanShifted
    q11EdgeS005G016082P05AtanIndex_exact q11EdgeS005G016082P05AtanRatio_exact q11EdgeS005G016082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082P05AtanSeries.lo = N3.frac (54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c197072c92a1b066
  have hBridge9 : q11EdgeS005G016082P05AtanSeries.hi = N3.frac (54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89234888eff13a9b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (54728642412052594996469306311015637616988574104278751826348661143266980170666488824756429598985036754708242267575295407263964705823061774017054089221415519 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G016082P05AtanSeries.lo) = N3.frac (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (54728642429218020222175345137017642870274533714643025499614387912628479664118301130097870369933527153904894711097275317830126046001816315392153386494549409 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G016082P05AtanSeries.hi) = N3.frac (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082P05AtanShifted.lo = N3.frac (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_977c5d698a4476cc
  have hBridge21 : q11EdgeS005G016082P05AtanShifted.hi = N3.frac (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5199e68d1dbcca0b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G016082P05AtanSeries.lo) = q11EdgeS005G016082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G016082P05AtanSeries.hi) = q11EdgeS005G016082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_53f99fbb96f6275a : q11EdgeS005G016082P05AtanPositive.lo = N3.frac (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8eb94b9838a2732d : q11EdgeS005G016082P05AtanPositive.hi = N3.frac (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082P05AtanPositive_exact : atanP q11EdgeS005G016082P05AtanMagnitude = q11EdgeS005G016082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082P05AtanMagnitude q11EdgeS005G016082P05AtanReduced q11EdgeS005G016082P05AtanShifted q11EdgeS005G016082P05AtanPositive
    q11EdgeS005G016082P05AtanReduced_exact q11EdgeS005G016082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P05AtanMagnitude = N3.frac (22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (22271215037307752323 : Int) * 1 ≤ (1 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P05AtanShifted.lo = N3.frac (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_977c5d698a4476cc
  have hBridge10 : q11EdgeS005G016082P05AtanShifted.hi = N3.frac (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5199e68d1dbcca0b
  have hBridge11 : q11EdgeS005G016082P05AtanPositive.lo = N3.frac (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53f99fbb96f6275a
  have hBridge12 : q11EdgeS005G016082P05AtanPositive.hi = N3.frac (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eb94b9838a2732d
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G016082P05AtanShifted.lo = q11EdgeS005G016082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G016082P05AtanShifted.hi = q11EdgeS005G016082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G016082P05AtanValue_exact : atanI q11EdgeS005G016082P05AtanArgument = q11EdgeS005G016082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082P05AtanArgument q11EdgeS005G016082P05AtanMagnitude q11EdgeS005G016082P05AtanPositive q11EdgeS005G016082P05AtanValue
    q11EdgeS005G016082P05AtanMagnitude_exact q11EdgeS005G016082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P05AtanArgument = N3.frac (-22271215037307752323) (87999569827500000000) := by simp only [q11EdgeS005G016082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (87999569827500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-22271215037307752323 : Int) * 1 < (0 : Int) * 87999569827500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G016082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082P05AtanPositive.lo = N3.frac (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_53f99fbb96f6275a
  have hBridge10 : q11EdgeS005G016082P05AtanPositive.hi = N3.frac (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8eb94b9838a2732d
  have hBridge11 : (-q11EdgeS005G016082P05AtanPositive.hi) = N3.frac (-446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-272545195492 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 644096937892157751241953577885366983029692934078581118963165397357485689688670622357534821605306002916443503014532354606042441200755472858038823653054223251024591481470976 rfl
  have hInt14 : (-446162621864053534363499733140442319592492802230763087017788064451117467196267820404551645345596449554320165950981701220989694525464555328317288933171757641699457760068049 : Int) * 1099511627776 < ((-272545195492 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1155828354254835785559122226479857672873610788626617287314603885795472645993074559828950790074629943847004869623723790396523370824505849530720740864321776748975408518529023 rfl
  have hBridge15 : (rdn (-q11EdgeS005G016082P05AtanPositive.hi)) = N3.frac (-272545195492) 1099511627776 := root129_rdn_cert (-272545195492 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G016082P05AtanPositive.lo) = N3.frac (-446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-272545195490 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 644096941850235326929732066592504600697275450135552911591822943216122271438859846465544572716789906788864312537048126984258868576799409895951246942620906187002546673942527 rfl
  have hInt19 : (-446162621862416511843105101936908334154128729730236118076191558441429278455091770563398560631959581733358768858297910039727224837437231028369616253701967925198000642752047 : Int) * 1099511627776 ≤ (-272545195490 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1155828350296758209871343737772720055206028272569645494685946339936836064242885335720941038963146039974584060101208018018306943448461912492808317574755093812997453326057472 rfl
  have hBridge20 : (rup (-q11EdgeS005G016082P05AtanPositive.lo)) = N3.frac (-272545195490) 1099511627776 := root129_rup_cert (-272545195490 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G016082P05AtanValue.lo = N3.frac (-68136298873) (274877906944) := by simp only [q11EdgeS005G016082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G016082P05AtanValue.hi = N3.frac (-136272597745) (549755813888) := by simp only [q11EdgeS005G016082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-272545195492 : Int) * 274877906944 = (-68136298873 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G016082P05AtanPositive.hi)) = q11EdgeS005G016082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-272545195490 : Int) * 549755813888 = (-136272597745 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G016082P05AtanPositive.lo)) = q11EdgeS005G016082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G016082P05 : EV := ⟨⟨((-16365853999 : Rat) / 1099511627776), ((-16365853995 : Rat) / 1099511627776)⟩, ⟨((168777480797 : Rat) / 2199023255552), ((168777480799 : Rat) / 2199023255552)⟩, ⟨((-68136298873 : Rat) / 274877906944), ((-136272597745 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G016082P05AtU_exact : edge q11EdgeS005G016082P05U q11EdgeS005G016082Y = q11EdgeS005G016082P05 := by
  refine q11Edge082_exact q11EdgeS005G016082P05U q11EdgeS005G016082Y q11EdgeS005G016082P05LogArgument q11EdgeS005G016082P05AtanArgument q11EdgeS005G016082P05LogValue q11EdgeS005G016082P05AtanValue q11EdgeS005G016082P05
    q11EdgeS005G016082P05LogArgument_exact q11EdgeS005G016082P05AtanArgument_exact q11EdgeS005G016082P05LogValue_exact q11EdgeS005G016082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082P05U = N3.frac (-22271215037307752323) (84067708776148802500) := by simp only [q11EdgeS005G016082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (84067708776148802500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-22271215037307752323 : Int) * 1 < (0 : Int) * 84067708776148802500 := by decide +kernel
  have hBridge19 : q11EdgeS005G016082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082P05LogValue.lo = N3.frac (168777480797) (1099511627776) := by simp only [q11EdgeS005G016082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082P05LogValue.hi = N3.frac (168777480799) (1099511627776) := by simp only [q11EdgeS005G016082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (168777480797 : Int) * (2199023255552 : Int) = (168777480797 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.lo) = N3.frac (168777480797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (168777480799 : Int) * (2199023255552 : Int) = (168777480799 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.hi) = N3.frac (168777480799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082P05AtanValue.lo = N3.frac (-68136298873) (274877906944) := by simp only [q11EdgeS005G016082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082P05AtanValue.hi = N3.frac (-136272597745) (549755813888) := by simp only [q11EdgeS005G016082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((168777480799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2030245774753 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2030245774753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-22271215037307752323 : Int) * (-2030245774753 : Int) * (184866846639724181282336276480000 : Int) = (45216040228109541414302170501219 : Int) * 84067708776148802500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.hi) - (1 : Rat))) = N3.frac (45216040228109541414302170501219) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (144427223937284516626825216 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (-68136298873 : Int) * (144427223937284516626825216 : Int) = (-37474781190387331590046875 : Int) * 33627083510459521 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082P05AtanValue.lo) = N3.frac (-37474781190387331590046875) (144427223937284516626825216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (144427223937284516626825216 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((45216040228109541414302170501219 : Int) * 144427223937284516626825216 + (-37474781190387331590046875 : Int) * 184866846639724181282336276480000) * (184866846639724181282336276480000 : Int) = (-2751679695586243020957829498781 : Int) * 184866846639724181282336276480000 * 144427223937284516626825216 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P05AtanValue.lo)) = N3.frac (-2751679695586243020957829498781) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((168777480797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2030245774755 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2030245774755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (84067708776148802500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (36973369327944836256467255296000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-22271215037307752323 : Int) * (-2030245774755 : Int) * (36973369327944836256467255296000 : Int) = (9043208045630816768875357201173 : Int) * 84067708776148802500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.lo) - (1 : Rat))) = N3.frac (9043208045630816768875357201173) (36973369327944836256467255296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (-136272597745 : Int) * (288854447874569033253650432 : Int) = (-74949562380224665868671875 : Int) * 33627083510459521 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082P05AtanValue.hi) = N3.frac (-74949562380224665868671875) (288854447874569033253650432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (36973369327944836256467255296000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (288854447874569033253650432 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (36973369327944836256467255296000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9043208045630816768875357201173 : Int) * 288854447874569033253650432 + (-74949562380224665868671875 : Int) * 36973369327944836256467255296000) * (36973369327944836256467255296000 : Int) = (-550335939037940462314642798827 : Int) * 36973369327944836256467255296000 * 288854447874569033253650432 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P05AtanValue.hi)) = N3.frac (-550335939037940462314642798827) (36973369327944836256467255296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (184866846639724181282336276480000 : Nat) := by decide +kernel
  have hInt79 : (-16365853999 : Int) * 184866846639724181282336276480000 ≤ (-2751679695586243020957829498781 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-2751679695586243020957829498781 : Int) * 1099511627776 < ((-16365853999 : Int)+1) * 184866846639724181282336276480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P05AtanValue.lo))) = N3.frac (-16365853999) 1099511627776 := root129_rdn_cert (-16365853999 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36973369327944836256467255296000 : Nat) := by decide +kernel
  have hInt83 : ((-16365853995 : Int)-1) * 36973369327944836256467255296000 < (-550335939037940462314642798827 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-550335939037940462314642798827 : Int) * 1099511627776 ≤ (-16365853995 : Int) * 36973369327944836256467255296000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P05AtanValue.hi))) = N3.frac (-16365853995) 1099511627776 := root129_rup_cert (-16365853995 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082P05.g.lo = N3.frac (-16365853999) (1099511627776) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-16365853999 : Int) * 1099511627776 = (-16365853999 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P05AtanValue.lo))) = q11EdgeS005G016082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082P05.g.hi = N3.frac (-16365853995) (1099511627776) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-16365853995 : Int) * 1099511627776 = (-16365853995 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082P05AtanValue.hi))) = q11EdgeS005G016082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082P05.l.lo = N3.frac (168777480797) (2199023255552) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (168777480797 : Int) * 2199023255552 = (168777480797 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.lo) = q11EdgeS005G016082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082P05.l.hi = N3.frac (168777480799) (2199023255552) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (168777480799 : Int) * 2199023255552 = (168777480799 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082P05LogValue.hi) = q11EdgeS005G016082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082P05.a.lo = N3.frac (-68136298873) (274877906944) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-68136298873 : Int) * 274877906944 = (-68136298873 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082P05AtanValue.lo = q11EdgeS005G016082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082P05.a.hi = N3.frac (-136272597745) (549755813888) := by simp only [q11EdgeS005G016082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-136272597745 : Int) * 549755813888 = (-136272597745 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082P05AtanValue.hi = q11EdgeS005G016082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082P05_exact : edge (q11EdgeS005G016082X - pinnedEdge 5) q11EdgeS005G016082Y = q11EdgeS005G016082P05 := by
  rw [q11EdgeS005G016082P05U_exact]
  exact q11EdgeS005G016082P05AtU_exact

end Li2Lean.P0.Q11Data
end
