/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G004.Coordinates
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

def q11EdgeS005G004082P05U : Rat := ((125868897542896245517 : Rat) / 266874612228934602500)
def q11EdgeS005G004082P05LogArgument : Rat := ((106487749523313479538669865394454742597289 : Rat) / 71222058652344210483534512221833006250000)
def q11EdgeS005G004082P05AtanArgument : Rat := ((9682222887915095809 : Rat) / 23159438393750000000)
theorem q11EdgeS005G004082P05U_exact : q11EdgeS005G004082X - pinnedEdge 5 = q11EdgeS005G004082P05U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (28 : Int) * 533749224457869205000) * (266874612228934602500 : Int) = (125868897542896245517 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 5) = N3.frac (125868897542896245517) (266874612228934602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P05U = N3.frac (125868897542896245517) (266874612228934602500) := by simp only [q11EdgeS005G004082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (125868897542896245517 : Int) * 266874612228934602500 = (125868897542896245517 : Int) * 266874612228934602500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 5) = q11EdgeS005G004082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P05LogArgument_exact : q11EdgeS005G004082P05U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P05LogArgument := by
  have hBridge1 : q11EdgeS005G004082P05U = N3.frac (125868897542896245517) (266874612228934602500) := by simp only [q11EdgeS005G004082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (125868897542896245517 : Int) * (125868897542896245517 : Int) * (71222058652344210483534512221833006250000 : Int) = (15842979368664112512068302894454742597289 : Int) * 266874612228934602500 * 266874612228934602500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P05U * q11EdgeS005G004082P05U) = N3.frac (15842979368664112512068302894454742597289) (71222058652344210483534512221833006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05U ^ 2) = (q11EdgeS005G004082P05U * q11EdgeS005G004082P05U) := pow_two q11EdgeS005G004082P05U
  have hBridge8 : (q11EdgeS005G004082P05U ^ 2) = N3.frac (15842979368664112512068302894454742597289) (71222058652344210483534512221833006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((15842979368664112512068302894454742597289 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 71222058652344210483534512221833006250000) * (71222058652344210483534512221833006250000 : Int) = (106487749523313479538669865394454742597289 : Int) * 71222058652344210483534512221833006250000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P05U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (106487749523313479538669865394454742597289) (71222058652344210483534512221833006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P05LogArgument = N3.frac (106487749523313479538669865394454742597289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106487749523313479538669865394454742597289 : Int) * 71222058652344210483534512221833006250000 = (106487749523313479538669865394454742597289 : Int) * 71222058652344210483534512221833006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P05U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P05AtanArgument_exact : q11EdgeS005G004082P05U / q11EdgeS005G004082Y = q11EdgeS005G004082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P05U = N3.frac (125868897542896245517) (266874612228934602500) := by simp only [q11EdgeS005G004082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (125868897542896245517 : Int) * 106749844891573841 * (23159438393750000000 : Int) = (9682222887915095809 : Int) * 266874612228934602500 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P05U / q11EdgeS005G004082Y) = N3.frac (9682222887915095809) (23159438393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P05AtanArgument = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9682222887915095809 : Int) * 23159438393750000000 = (9682222887915095809 : Int) * 23159438393750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P05U / q11EdgeS005G004082Y) = q11EdgeS005G004082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P05LogK : Int := 1
def q11EdgeS005G004082P05LogDown : Rat := ((410984044241 : Rat) / 549755813888)
def q11EdgeS005G004082P05LogUp : Rat := ((821968088483 : Rat) / 1099511627776)
def q11EdgeS005G004082P05LogY : Rat := ((-138771769647 : Rat) / 960739858129)
theorem q11EdgeS005G004082P05LogK_exact : logRed q11EdgeS005G004082P05LogArgument = q11EdgeS005G004082P05LogK := by
  have hBridge1 : q11EdgeS005G004082P05LogArgument = N3.frac (106487749523313479538669865394454742597289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (71222058652344210483534512221833006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-16638039612551791358675508614003097390391 : Int) * 106487749523313479538669865394454742597289 + (24876385607846612365723101826411558193973 : Int) * 71222058652344210483534512221833006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P05LogArgument.num = (106487749523313479538669865394454742597289 : Int) ∧ q11EdgeS005G004082P05LogArgument.den = (71222058652344210483534512221833006250000 : Nat) := N3.canonical hInt2 (-16638039612551791358675508614003097390391) (24876385607846612365723101826411558193973) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 106487749523313479538669865394454742597289 := by decide +kernel
  have hInt6 : (106487749523313479538669865394454742597289 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 106487749523313479538669865394454742597289 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 71222058652344210483534512221833006250000 := by decide +kernel
  have hInt9 : (71222058652344210483534512221833006250000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 71222058652344210483534512221833006250000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (142444117304688420967069024443666012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (106487749523313479538669865394454742597289 : Int) * 1 * (142444117304688420967069024443666012500000 : Int) = (106487749523313479538669865394454742597289 : Int) * 71222058652344210483534512221833006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P05LogArgument / pow2z (1 : Int)) = N3.frac (106487749523313479538669865394454742597289) (142444117304688420967069024443666012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (142444117304688420967069024443666012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (106487749523313479538669865394454742597289 : Int) * 3 ≤ (4 : Int) * 142444117304688420967069024443666012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (142444117304688420967069024443666012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 142444117304688420967069024443666012500000 ≤ (106487749523313479538669865394454742597289 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 106487749523313479538669865394454742597289 : Int) - (Nat.log2 71222058652344210483534512221833006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G004082P05LogDown_exact : rdn (q11EdgeS005G004082P05LogArgument / pow2z q11EdgeS005G004082P05LogK) = q11EdgeS005G004082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogArgument = N3.frac (106487749523313479538669865394454742597289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (142444117304688420967069024443666012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106487749523313479538669865394454742597289 : Int) * 1 * (142444117304688420967069024443666012500000 : Int) = (106487749523313479538669865394454742597289 : Int) * 71222058652344210483534512221833006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P05LogArgument / pow2z q11EdgeS005G004082P05LogK) = N3.frac (106487749523313479538669865394454742597289) (142444117304688420967069024443666012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (142444117304688420967069024443666012500000 : Nat) := by decide +kernel
  have hInt17 : (821968088482 : Int) * 142444117304688420967069024443666012500000 ≤ (106487749523313479538669865394454742597289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (106487749523313479538669865394454742597289 : Int) * 1099511627776 < ((821968088482 : Int)+1) * 142444117304688420967069024443666012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P05LogArgument / pow2z q11EdgeS005G004082P05LogK)) = N3.frac (821968088482) 1099511627776 := root129_rdn_cert (821968088482 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P05LogDown = N3.frac (410984044241) (549755813888) := by simp only [q11EdgeS005G004082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (821968088482 : Int) * 549755813888 = (410984044241 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P05LogArgument / pow2z q11EdgeS005G004082P05LogK)) = q11EdgeS005G004082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P05LogUp_exact : rup (q11EdgeS005G004082P05LogArgument / pow2z q11EdgeS005G004082P05LogK) = q11EdgeS005G004082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogArgument = N3.frac (106487749523313479538669865394454742597289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (142444117304688420967069024443666012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106487749523313479538669865394454742597289 : Int) * 1 * (142444117304688420967069024443666012500000 : Int) = (106487749523313479538669865394454742597289 : Int) * 71222058652344210483534512221833006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P05LogArgument / pow2z q11EdgeS005G004082P05LogK) = N3.frac (106487749523313479538669865394454742597289) (142444117304688420967069024443666012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (142444117304688420967069024443666012500000 : Nat) := by decide +kernel
  have hInt17 : ((821968088483 : Int)-1) * 142444117304688420967069024443666012500000 < (106487749523313479538669865394454742597289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (106487749523313479538669865394454742597289 : Int) * 1099511627776 ≤ (821968088483 : Int) * 142444117304688420967069024443666012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P05LogArgument / pow2z q11EdgeS005G004082P05LogK)) = N3.frac (821968088483) 1099511627776 := root129_rup_cert (821968088483 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P05LogUp = N3.frac (821968088483) (1099511627776) := by simp only [q11EdgeS005G004082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (821968088483 : Int) * 1099511627776 = (821968088483 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P05LogArgument / pow2z q11EdgeS005G004082P05LogK)) = q11EdgeS005G004082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P05LogY_exact : logCoordinate q11EdgeS005G004082P05LogDown = q11EdgeS005G004082P05LogY := by
  have hBridge1 : q11EdgeS005G004082P05LogDown = N3.frac (410984044241) (549755813888) := by simp only [q11EdgeS005G004082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((410984044241 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138771769647 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P05LogDown - (1 : Rat)) = N3.frac (-138771769647) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((410984044241 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (960739858129 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P05LogDown + (1 : Rat)) = N3.frac (960739858129) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-138771769647 : Int) * 549755813888 * (960739858129 : Int) = (-138771769647 : Int) * 549755813888 * (960739858129 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P05LogDown - (1 : Rat)) / (q11EdgeS005G004082P05LogDown + (1 : Rat))) = N3.frac (-138771769647) (960739858129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P05LogDown = ((q11EdgeS005G004082P05LogDown - (1 : Rat)) / (q11EdgeS005G004082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P05LogDown = N3.frac (-138771769647) (960739858129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-138771769647 : Int) * 960739858129 = (-138771769647 : Int) * 960739858129 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P05LogDown = q11EdgeS005G004082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P05LogH0 : Rat := ((37108103708508307369714243804298831104745628065800027871452708413968912985627281917520497827979067407429107997352456270356 : Rat) / 36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055)
def q11EdgeS005G004082P05LogH1 : Rat := ((40429030550193790448066805994284894824350084299321024304099273930583783687301698512931886103554967 : Rat) / 119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565)
def q11EdgeS005G004082P05LogH2 : Rat := ((8781266279860387619788869622457864479941873122901113777014941457909943456 : Rat) / 43251138228930613397710412202631347374411449064587589484931972239879309655)
def q11EdgeS005G004082P05LogH3 : Rat := ((9526319433015103407589172143433225212167131905015 : Rat) / 65601528676527462297780295668638694997169900957837)
def q11EdgeS005G004082P05LogH4 : Rat := ((10326550261433681795728532 : Rat) / 91379086424775373690683459)
def q11EdgeS005G004082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P05LogP1 : Rat := ((19257604050960030504609 : Rat) / 923021074997731047380641)
def q11EdgeS005G004082P05LogP2 : Rat := ((370855313783552177168285302702679811170242881 : Rat) / 851967904889967042828315528164138896067141570881)
def q11EdgeS005G004082P05LogP3 : Rat := ((7141784793038187644450841206533952185310236555243593157851519938529 : Rat) / 786384331435102061776552949138751770443844528447047081544217677088714721)
def q11EdgeS005G004082P05LogP4 : Rat := ((137533663761496945445105813559364094228540082497071533010537384311118315919333620531180161 : Rat) / 725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161)
def q11EdgeS005G004082P05LogP5 : Rat := ((2648568840396778323287973217440231974740910904042320427212479497387073946651800480723558353210819862583119862049 : Rat) / 669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201)
def q11EdgeS005G004082P05LogP6 : Rat := ((51005090030071508725840475425952607773670086708383084467728834637051344799829776175372069434731441592768172965064536297818431938683841 : Rat) / 618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841)
theorem q11EdgeS005G004082P05LogH6_exact : hsum (q11EdgeS005G004082P05LogY ^ 2) 6 0 = q11EdgeS005G004082P05LogH6 := by
  have hBridge1 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge8 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P05LogH5_exact : hsum (q11EdgeS005G004082P05LogY ^ 2) 5 1 = q11EdgeS005G004082P05LogH5 := by
  have hBridge1 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge8 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19257604050960030504609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 923021074997731047380641 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH6)) = q11EdgeS005G004082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 5 0 q11EdgeS005G004082P05LogH6 q11EdgeS005G004082P05LogH5 q11EdgeS005G004082P05LogH6_exact hBridge32
theorem q11EdgeS005G004082P05LogH4_exact : hsum (q11EdgeS005G004082P05LogY ^ 2) 4 2 = q11EdgeS005G004082P05LogH4 := by
  have hBridge1 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge8 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogH4 = N3.frac (10326550261433681795728532) (91379086424775373690683459) := by simp only [q11EdgeS005G004082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10153231824975041521187051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19257604050960030504609 : Int) * (1 : Int) * (10153231824975041521187051 : Int) = (19257604050960030504609 : Int) * 923021074997731047380641 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH5) = N3.frac (19257604050960030504609) (10153231824975041521187051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10153231824975041521187051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (91379086424775373690683459 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10153231824975041521187051 + (19257604050960030504609 : Int) * 9) * (91379086424775373690683459 : Int) = (10326550261433681795728532 : Int) * 9 * 10153231824975041521187051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH5)) = N3.frac (10326550261433681795728532) (91379086424775373690683459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91379086424775373690683459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91379086424775373690683459 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10326550261433681795728532 : Int) * 91379086424775373690683459 = (10326550261433681795728532 : Int) * 91379086424775373690683459 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH5)) = q11EdgeS005G004082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 4 1 q11EdgeS005G004082P05LogH5 q11EdgeS005G004082P05LogH4 q11EdgeS005G004082P05LogH5_exact hBridge32
theorem q11EdgeS005G004082P05LogH3_exact : hsum (q11EdgeS005G004082P05LogY ^ 2) 3 3 = q11EdgeS005G004082P05LogH3 := by
  have hBridge1 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge8 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogH3 = N3.frac (9526319433015103407589172143433225212167131905015) (65601528676527462297780295668638694997169900957837) := by simp only [q11EdgeS005G004082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P05LogH4 = N3.frac (10326550261433681795728532) (91379086424775373690683459) := by simp only [q11EdgeS005G004082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (91379086424775373690683459 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9371646953789637471111470809805527856738557279691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19257604050960030504609 : Int) * (10326550261433681795728532 : Int) * (9371646953789637471111470809805527856738557279691 : Int) = (22096068460780848068243047661099622204082089332 : Int) * 923021074997731047380641 * 91379086424775373690683459 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH4) = N3.frac (22096068460780848068243047661099622204082089332) (9371646953789637471111470809805527856738557279691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9371646953789637471111470809805527856738557279691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65601528676527462297780295668638694997169900957837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9371646953789637471111470809805527856738557279691 + (22096068460780848068243047661099622204082089332 : Int) * 7) * (65601528676527462297780295668638694997169900957837 : Int) = (9526319433015103407589172143433225212167131905015 : Int) * 7 * 9371646953789637471111470809805527856738557279691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH4)) = N3.frac (9526319433015103407589172143433225212167131905015) (65601528676527462297780295668638694997169900957837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65601528676527462297780295668638694997169900957837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65601528676527462297780295668638694997169900957837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9526319433015103407589172143433225212167131905015 : Int) * 65601528676527462297780295668638694997169900957837 = (9526319433015103407589172143433225212167131905015 : Int) * 65601528676527462297780295668638694997169900957837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH4)) = q11EdgeS005G004082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 3 2 q11EdgeS005G004082P05LogH4 q11EdgeS005G004082P05LogH3 q11EdgeS005G004082P05LogH4_exact hBridge32
theorem q11EdgeS005G004082P05LogH2_exact : hsum (q11EdgeS005G004082P05LogY ^ 2) 2 4 = q11EdgeS005G004082P05LogH2 := by
  have hBridge1 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge8 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogH2 = N3.frac (8781266279860387619788869622457864479941873122901113777014941457909943456) (43251138228930613397710412202631347374411449064587589484931972239879309655) := by simp only [q11EdgeS005G004082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P05LogH3 = N3.frac (9526319433015103407589172143433225212167131905015) (65601528676527462297780295668638694997169900957837) := by simp only [q11EdgeS005G004082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65601528676527462297780295668638694997169900957837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8650227645786122679542082440526269474882289812917517896986394447975861931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19257604050960030504609 : Int) * (9526319433015103407589172143433225212167131905015 : Int) * (8650227645786122679542082440526269474882289812917517896986394447975861931 : Int) = (26207726814852988049357436386319001011916661996719176005709401986816305 : Int) * 923021074997731047380641 * 65601528676527462297780295668638694997169900957837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH3) = N3.frac (26207726814852988049357436386319001011916661996719176005709401986816305) (8650227645786122679542082440526269474882289812917517896986394447975861931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8650227645786122679542082440526269474882289812917517896986394447975861931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43251138228930613397710412202631347374411449064587589484931972239879309655 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8650227645786122679542082440526269474882289812917517896986394447975861931 + (26207726814852988049357436386319001011916661996719176005709401986816305 : Int) * 5) * (43251138228930613397710412202631347374411449064587589484931972239879309655 : Int) = (8781266279860387619788869622457864479941873122901113777014941457909943456 : Int) * 5 * 8650227645786122679542082440526269474882289812917517896986394447975861931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH3)) = N3.frac (8781266279860387619788869622457864479941873122901113777014941457909943456) (43251138228930613397710412202631347374411449064587589484931972239879309655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43251138228930613397710412202631347374411449064587589484931972239879309655 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43251138228930613397710412202631347374411449064587589484931972239879309655 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8781266279860387619788869622457864479941873122901113777014941457909943456 : Int) * 43251138228930613397710412202631347374411449064587589484931972239879309655 = (8781266279860387619788869622457864479941873122901113777014941457909943456 : Int) * 43251138228930613397710412202631347374411449064587589484931972239879309655 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH3)) = q11EdgeS005G004082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 2 3 q11EdgeS005G004082P05LogH3 q11EdgeS005G004082P05LogH2 q11EdgeS005G004082P05LogH3_exact hBridge32
theorem q11EdgeS005G004082P05LogH1_exact : hsum (q11EdgeS005G004082P05LogY ^ 2) 1 5 = q11EdgeS005G004082P05LogH1 := by
  have hBridge1 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge8 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogH1 = N3.frac (40429030550193790448066805994284894824350084299321024304099273930583783687301698512931886103554967) (119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565) := by simp only [q11EdgeS005G004082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P05LogH2 = N3.frac (8781266279860387619788869622457864479941873122901113777014941457909943456) (43251138228930613397710412202631347374411449064587589484931972239879309655) := by simp only [q11EdgeS005G004082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43251138228930613397710412202631347374411449064587589484931972239879309655 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39921712102942996095389276914503706463647175215605966993394510497192638063940379091080259091388855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19257604050960030504609 : Int) * (8781266279860387619788869622457864479941873122901113777014941457909943456 : Int) * (39921712102942996095389276914503706463647175215605966993394510497192638063940379091080259091388855 : Int) = (169106149083598117559176359927062786900969694571685770234921144463715207787106473950542337388704 : Int) * 923021074997731047380641 * 43251138228930613397710412202631347374411449064587589484931972239879309655 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH2) = N3.frac (169106149083598117559176359927062786900969694571685770234921144463715207787106473950542337388704) (39921712102942996095389276914503706463647175215605966993394510497192638063940379091080259091388855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39921712102942996095389276914503706463647175215605966993394510497192638063940379091080259091388855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39921712102942996095389276914503706463647175215605966993394510497192638063940379091080259091388855 + (169106149083598117559176359927062786900969694571685770234921144463715207787106473950542337388704 : Int) * 3) * (119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565 : Int) = (40429030550193790448066805994284894824350084299321024304099273930583783687301698512931886103554967 : Int) * 3 * 39921712102942996095389276914503706463647175215605966993394510497192638063940379091080259091388855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH2)) = N3.frac (40429030550193790448066805994284894824350084299321024304099273930583783687301698512931886103554967) (119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40429030550193790448066805994284894824350084299321024304099273930583783687301698512931886103554967 : Int) * 119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565 = (40429030550193790448066805994284894824350084299321024304099273930583783687301698512931886103554967 : Int) * 119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH2)) = q11EdgeS005G004082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 1 4 q11EdgeS005G004082P05LogH2 q11EdgeS005G004082P05LogH1 q11EdgeS005G004082P05LogH2_exact hBridge32
theorem q11EdgeS005G004082P05LogH0_exact : hsum (q11EdgeS005G004082P05LogY ^ 2) 0 6 = q11EdgeS005G004082P05LogH0 := by
  have hBridge1 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge8 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P05LogH0 = N3.frac (37108103708508307369714243804298831104745628065800027871452708413968912985627281917520497827979067407429107997352456270356) (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055) := by simp only [q11EdgeS005G004082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P05LogH1 = N3.frac (40429030550193790448066805994284894824350084299321024304099273930583783687301698512931886103554967) (119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565) := by simp only [q11EdgeS005G004082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19257604050960030504609 : Int) * (40429030550193790448066805994284894824350084299321024304099273930583783687301698512931886103554967 : Int) * (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 : Int) = (259522087499932923272499286444233682463488151856257757913039820135472290206571330515262939830317211808286113265926114301 : Int) * 923021074997731047380641 * 119765136308828988286167830743511119390941525646817900980183531491577914191821137273240777274166565 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH1) = N3.frac (259522087499932923272499286444233682463488151856257757913039820135472290206571330515262939830317211808286113265926114301) (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 + (259522087499932923272499286444233682463488151856257757913039820135472290206571330515262939830317211808286113265926114301 : Int) * 1) * (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 : Int) = (37108103708508307369714243804298831104745628065800027871452708413968912985627281917520497827979067407429107997352456270356 : Int) * 1 * 36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH1)) = N3.frac (37108103708508307369714243804298831104745628065800027871452708413968912985627281917520497827979067407429107997352456270356) (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37108103708508307369714243804298831104745628065800027871452708413968912985627281917520497827979067407429107997352456270356 : Int) * 36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 = (37108103708508307369714243804298831104745628065800027871452708413968912985627281917520497827979067407429107997352456270356 : Int) * 36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P05LogY ^ 2) * q11EdgeS005G004082P05LogH1)) = q11EdgeS005G004082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 0 5 q11EdgeS005G004082P05LogH1 q11EdgeS005G004082P05LogH0 q11EdgeS005G004082P05LogH1_exact hBridge32
theorem q11EdgeS005G004082P05LogP0_exact : (q11EdgeS005G004082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P05LogP0 := by
  have hBridge1 : q11EdgeS005G004082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P05LogP1_exact : (q11EdgeS005G004082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P05LogP1 := by
  have hBridge1 : q11EdgeS005G004082P05LogP1 = N3.frac (19257604050960030504609) (923021074997731047380641) := by simp only [q11EdgeS005G004082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge10 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (19257604050960030504609 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 1 * 923021074997731047380641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P05LogP0 * (q11EdgeS005G004082P05LogY ^ 2)) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19257604050960030504609 : Int) * 923021074997731047380641 = (19257604050960030504609 : Int) * 923021074997731047380641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P05LogP0 * (q11EdgeS005G004082P05LogY ^ 2)) = q11EdgeS005G004082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 0 q11EdgeS005G004082P05LogP0 q11EdgeS005G004082P05LogP1 q11EdgeS005G004082P05LogP0_exact hBridge19
theorem q11EdgeS005G004082P05LogP2_exact : (q11EdgeS005G004082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P05LogP2 := by
  have hBridge1 : q11EdgeS005G004082P05LogP2 = N3.frac (370855313783552177168285302702679811170242881) (851967904889967042828315528164138896067141570881) := by simp only [q11EdgeS005G004082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P05LogP1 = N3.frac (19257604050960030504609) (923021074997731047380641) := by simp only [q11EdgeS005G004082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge10 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge9.trans hBridge8
  have hInt11 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (851967904889967042828315528164138896067141570881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19257604050960030504609 : Int) * (19257604050960030504609 : Int) * (851967904889967042828315528164138896067141570881 : Int) = (370855313783552177168285302702679811170242881 : Int) * 923021074997731047380641 * 923021074997731047380641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P05LogP1 * (q11EdgeS005G004082P05LogY ^ 2)) = N3.frac (370855313783552177168285302702679811170242881) (851967904889967042828315528164138896067141570881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (851967904889967042828315528164138896067141570881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (851967904889967042828315528164138896067141570881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (370855313783552177168285302702679811170242881 : Int) * 851967904889967042828315528164138896067141570881 = (370855313783552177168285302702679811170242881 : Int) * 851967904889967042828315528164138896067141570881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P05LogP1 * (q11EdgeS005G004082P05LogY ^ 2)) = q11EdgeS005G004082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 1 q11EdgeS005G004082P05LogP1 q11EdgeS005G004082P05LogP2 q11EdgeS005G004082P05LogP1_exact hBridge19
theorem q11EdgeS005G004082P05LogP3_exact : (q11EdgeS005G004082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P05LogP3 := by
  have hBridge1 : q11EdgeS005G004082P05LogP3 = N3.frac (7141784793038187644450841206533952185310236555243593157851519938529) (786384331435102061776552949138751770443844528447047081544217677088714721) := by simp only [q11EdgeS005G004082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P05LogP2 = N3.frac (370855313783552177168285302702679811170242881) (851967904889967042828315528164138896067141570881) := by simp only [q11EdgeS005G004082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge10 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge9.trans hBridge8
  have hInt11 : (851967904889967042828315528164138896067141570881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (786384331435102061776552949138751770443844528447047081544217677088714721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (370855313783552177168285302702679811170242881 : Int) * (19257604050960030504609 : Int) * (786384331435102061776552949138751770443844528447047081544217677088714721 : Int) = (7141784793038187644450841206533952185310236555243593157851519938529 : Int) * 851967904889967042828315528164138896067141570881 * 923021074997731047380641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P05LogP2 * (q11EdgeS005G004082P05LogY ^ 2)) = N3.frac (7141784793038187644450841206533952185310236555243593157851519938529) (786384331435102061776552949138751770443844528447047081544217677088714721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (786384331435102061776552949138751770443844528447047081544217677088714721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (786384331435102061776552949138751770443844528447047081544217677088714721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7141784793038187644450841206533952185310236555243593157851519938529 : Int) * 786384331435102061776552949138751770443844528447047081544217677088714721 = (7141784793038187644450841206533952185310236555243593157851519938529 : Int) * 786384331435102061776552949138751770443844528447047081544217677088714721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P05LogP2 * (q11EdgeS005G004082P05LogY ^ 2)) = q11EdgeS005G004082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 2 q11EdgeS005G004082P05LogP2 q11EdgeS005G004082P05LogP3 q11EdgeS005G004082P05LogP2_exact hBridge19
theorem q11EdgeS005G004082P05LogP4_exact : (q11EdgeS005G004082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P05LogP4 := by
  have hBridge1 : q11EdgeS005G004082P05LogP4 = N3.frac (137533663761496945445105813559364094228540082497071533010537384311118315919333620531180161) (725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161) := by simp only [q11EdgeS005G004082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P05LogP3 = N3.frac (7141784793038187644450841206533952185310236555243593157851519938529) (786384331435102061776552949138751770443844528447047081544217677088714721) := by simp only [q11EdgeS005G004082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge10 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge9.trans hBridge8
  have hInt11 : (786384331435102061776552949138751770443844528447047081544217677088714721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7141784793038187644450841206533952185310236555243593157851519938529 : Int) * (19257604050960030504609 : Int) * (725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161 : Int) = (137533663761496945445105813559364094228540082497071533010537384311118315919333620531180161 : Int) * 786384331435102061776552949138751770443844528447047081544217677088714721 * 923021074997731047380641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P05LogP3 * (q11EdgeS005G004082P05LogY ^ 2)) = N3.frac (137533663761496945445105813559364094228540082497071533010537384311118315919333620531180161) (725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137533663761496945445105813559364094228540082497071533010537384311118315919333620531180161 : Int) * 725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161 = (137533663761496945445105813559364094228540082497071533010537384311118315919333620531180161 : Int) * 725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P05LogP3 * (q11EdgeS005G004082P05LogY ^ 2)) = q11EdgeS005G004082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 3 q11EdgeS005G004082P05LogP3 q11EdgeS005G004082P05LogP4 q11EdgeS005G004082P05LogP3_exact hBridge19
theorem q11EdgeS005G004082P05LogP5_exact : (q11EdgeS005G004082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P05LogP5 := by
  have hBridge1 : q11EdgeS005G004082P05LogP5 = N3.frac (2648568840396778323287973217440231974740910904042320427212479497387073946651800480723558353210819862583119862049) (669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201) := by simp only [q11EdgeS005G004082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P05LogP4 = N3.frac (137533663761496945445105813559364094228540082497071533010537384311118315919333620531180161) (725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161) := by simp only [q11EdgeS005G004082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge10 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge9.trans hBridge8
  have hInt11 : (725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137533663761496945445105813559364094228540082497071533010537384311118315919333620531180161 : Int) * (19257604050960030504609 : Int) * (669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201 : Int) = (2648568840396778323287973217440231974740910904042320427212479497387073946651800480723558353210819862583119862049 : Int) * 725849310962599929007077762081885572066312276647381218061718372676229782980734165292368347116161 * 923021074997731047380641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P05LogP4 * (q11EdgeS005G004082P05LogY ^ 2)) = N3.frac (2648568840396778323287973217440231974740910904042320427212479497387073946651800480723558353210819862583119862049) (669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2648568840396778323287973217440231974740910904042320427212479497387073946651800480723558353210819862583119862049 : Int) * 669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201 = (2648568840396778323287973217440231974740910904042320427212479497387073946651800480723558353210819862583119862049 : Int) * 669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P05LogP4 * (q11EdgeS005G004082P05LogY ^ 2)) = q11EdgeS005G004082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 4 q11EdgeS005G004082P05LogP4 q11EdgeS005G004082P05LogP5 q11EdgeS005G004082P05LogP4_exact hBridge19
theorem q11EdgeS005G004082P05LogP6_exact : (q11EdgeS005G004082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P05LogP6 := by
  have hBridge1 : q11EdgeS005G004082P05LogP6 = N3.frac (51005090030071508725840475425952607773670086708383084467728834637051344799829776175372069434731441592768172965064536297818431938683841) (618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841) := by simp only [q11EdgeS005G004082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P05LogP5 = N3.frac (2648568840396778323287973217440231974740910904042320427212479497387073946651800480723558353210819862583119862049) (669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201) := by simp only [q11EdgeS005G004082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge10 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge9.trans hBridge8
  have hInt11 : (669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2648568840396778323287973217440231974740910904042320427212479497387073946651800480723558353210819862583119862049 : Int) * (19257604050960030504609 : Int) * (618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841 : Int) = (51005090030071508725840475425952607773670086708383084467728834637051344799829776175372069434731441592768172965064536297818431938683841 : Int) * 669974211291061353571668082142810862223311634798977638427993974433335285371285647036458816148159094465833125165209639201 * 923021074997731047380641 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P05LogP5 * (q11EdgeS005G004082P05LogY ^ 2)) = N3.frac (51005090030071508725840475425952607773670086708383084467728834637051344799829776175372069434731441592768172965064536297818431938683841) (618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51005090030071508725840475425952607773670086708383084467728834637051344799829776175372069434731441592768172965064536297818431938683841 : Int) * 618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841 = (51005090030071508725840475425952607773670086708383084467728834637051344799829776175372069434731441592768172965064536297818431938683841 : Int) * 618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P05LogP5 * (q11EdgeS005G004082P05LogY ^ 2)) = q11EdgeS005G004082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05LogY ^ 2) 5 q11EdgeS005G004082P05LogP5 q11EdgeS005G004082P05LogP6 q11EdgeS005G004082P05LogP5_exact hBridge19
def q11EdgeS005G004082P05LogPositive : QI := ⟨((442253667675 : Rat) / 1099511627776), ((442253667731 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082P05LogPositive_exact : logPos q11EdgeS005G004082P05LogArgument q11EdgeS005G004082P05LogK = q11EdgeS005G004082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P05LogArgument q11EdgeS005G004082P05LogK q11EdgeS005G004082P05LogDown q11EdgeS005G004082P05LogUp q11EdgeS005G004082P05LogY q11EdgeS005G004082P05LogH0 q11EdgeS005G004082P05LogP6 q11EdgeS005G004082P05LogPositive
    q11EdgeS005G004082P05LogDown_exact q11EdgeS005G004082P05LogUp_exact q11EdgeS005G004082P05LogY_exact q11EdgeS005G004082P05LogH0_exact q11EdgeS005G004082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P05LogDown = N3.frac (410984044241) (549755813888) := by simp only [q11EdgeS005G004082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P05LogUp = N3.frac (821968088483) (1099511627776) := by simp only [q11EdgeS005G004082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P05LogY = N3.frac (-138771769647) (960739858129) := by simp only [q11EdgeS005G004082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P05LogH0 = N3.frac (37108103708508307369714243804298831104745628065800027871452708413968912985627281917520497827979067407429107997352456270356) (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055) := by simp only [q11EdgeS005G004082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P05LogP6 = N3.frac (51005090030071508725840475425952607773670086708383084467728834637051344799829776175372069434731441592768172965064536297818431938683841) (618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841) := by simp only [q11EdgeS005G004082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (410984044241 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (960739858129 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-138771769647 : Int) * 1 < (0 : Int) * 960739858129 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G004082P05LogY) = N3.frac (138771769647) (960739858129) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138771769647) (960739858129))
  have hInt18 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-138771769647 : Int) * (37108103708508307369714243804298831104745628065800027871452708413968912985627281917520497827979067407429107997352456270356 : Int) * (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 : Int) = (-5149557219874101264295857505424954338419118826477539626543414979277552709860456188056882977985074973801637671491280547419483586684332 : Int) * 960739858129 * 36848581621008374446441744517854597422282139913943770113539668593833440695420710587005234888148750195620821884086530156055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0) = N3.frac (-5149557219874101264295857505424954338419118826477539626543414979277552709860456188056882977985074973801637671491280547419483586684332) (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5149557219874101264295857505424954338419118826477539626543414979277552709860456188056882977985074973801637671491280547419483586684332 : Int) * (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 : Int) = (-10299114439748202528591715010849908676838237652955079253086829958555105419720912376113765955970149947603275342982561094838967173368664 : Int) * 1 * 35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) = N3.frac (-10299114439748202528591715010849908676838237652955079253086829958555105419720912376113765955970149947603275342982561094838967173368664) (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (594121832558873524462124690606827895484145510573397841871548362696193581826544398810247579233851262953635567821036820474816227721335112667932447731178489489 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138771769647 : Int) * (51005090030071508725840475425952607773670086708383084467728834637051344799829776175372069434731441592768172965064536297818431938683841 : Int) * (594121832558873524462124690606827895484145510573397841871548362696193581826544398810247579233851262953635567821036820474816227721335112667932447731178489489 : Int) = (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127 : Int) * 960739858129 * 618400316726632448723064328951315973245929128532807248526599827646853185995433467086192922350612392278208748176187244185395369764516535722107841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) = N3.frac (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127) (594121832558873524462124690606827895484145510573397841871548362696193581826544398810247579233851262953635567821036820474816227721335112667932447731178489489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (960739858129 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-138771769647 : Int) * (-138771769647 : Int) * (923021074997731047380641 : Int) = (19257604050960030504609 : Int) * 960739858129 * 960739858129 := by decide +kernel
  have hBridge37 : (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) = N3.frac (19257604050960030504609) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G004082P05LogY ^ 2) = (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogY) := pow_two q11EdgeS005G004082P05LogY
  have hBridge39 : (q11EdgeS005G004082P05LogY ^ 2) = N3.frac (19257604050960030504609) (923021074997731047380641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 923021074997731047380641 - (19257604050960030504609 : Int) * 1) * (923021074997731047380641 : Int) = (903763470946771016876032 : Int) * 1 * 923021074997731047380641 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2)) = N3.frac (903763470946771016876032) (923021074997731047380641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (594121832558873524462124690606827895484145510573397841871548362696193581826544398810247579233851262953635567821036820474816227721335112667932447731178489489 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (923021074997731047380641 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (581726272674742293039377570159009550711296677858955852631363647340861839039790891503407454983135980480868904645899465616352019717840900845457522099883081728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (903763470946771016876032 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127 : Int) * 923021074997731047380641 * (581726272674742293039377570159009550711296677858955852631363647340861839039790891503407454983135980480868904645899465616352019717840900845457522099883081728 : Int) = (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127 : Int) * 594121832558873524462124690606827895484145510573397841871548362696193581826544398810247579233851262953635567821036820474816227721335112667932447731178489489 * (903763470946771016876032 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))) = N3.frac (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127) (581726272674742293039377570159009550711296677858955852631363647340861839039790891503407454983135980480868904645899465616352019717840900845457522099883081728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (581726272674742293039377570159009550711296677858955852631363647340861839039790891503407454983135980480868904645899465616352019717840900845457522099883081728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127 : Int) * (290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864 : Int) = (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127 : Int) * 1 * 581726272674742293039377570159009550711296677858955852631363647340861839039790891503407454983135980480868904645899465616352019717840900845457522099883081728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2)))) = N3.frac (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127) (290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G004082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G004082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G004082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((821968088483 : Int) * 549755813888 - (410984044241 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G004082P05LogUp - q11EdgeS005G004082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (821968088482 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (410984044241 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (821968088482 : Int) = (1 : Int) * 1099511627776 * (410984044241 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P05LogUp - q11EdgeS005G004082P05LogDown) / q11EdgeS005G004082P05LogDown) = N3.frac (1) (821968088482) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10299114439748202528591715010849908676838237652955079253086829958555105419720912376113765955970149947603275342982561094838967173368664 : Int) * 290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864 - (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127 : Int) * 35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095) * (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) = (-4653981707261715910519193326404627442522614589923647427256090186908686211834892960488916692814418866905292789693343144818356588091642946438892112970285307609 : Int) * 35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 * 290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) = N3.frac (-4653981707261715910519193326404627442522614589923647427256090186908686211834892960488916692814418866905292789693343144818356588091642946438892112970285307609) (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G004082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4653981707261715910519193326404627442522614589923647427256090186908686211834892960488916692814418866905292789693343144818356588091642946438892112970285307609 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520) * (1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 : Int) = (613653302306864968573214130044505312230853517256052127834303718061928488112618325092041852213987834579264590158081510222800938775153595419814351904008125758943706272791159 : Int) * 15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) + ((q11EdgeS005G004082P05LogK : Rat) * L2.lo)) = N3.frac (613653302306864968573214130044505312230853517256052127834303718061928488112618325092041852213987834579264590158081510222800938775153595419814351904008125758943706272791159) (1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10299114439748202528591715010849908676838237652955079253086829958555105419720912376113765955970149947603275342982561094838967173368664 : Int) * 290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864 + (7078066604477579711840084932279259491506686784470253861587009445512644071873549024220301494114241114019859679780988809609729625625781611613174127 : Int) * 35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095) * (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) = (-4653981706483128584026659558102218099971896045857911880964362262134115172828502112582826300150185702552726267151158580042447819034572687620056135692836153639 : Int) * 35401901078822462511595350536946889434933752204332865967765491426853216737974428589327777677420351446389409413995671464888160930321095 * 290863136337371146519688785079504775355648338929477926315681823670430919519895445751703727491567990240434452322949732808176009858920450422728761049941540864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) = N3.frac (-4653981706483128584026659558102218099971896045857911880964362262134115172828502112582826300150185702552726267151158580042447819034572687620056135692836153639) (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (821968088482 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4653981706483128584026659558102218099971896045857911880964362262134115172828502112582826300150185702552726267151158580042447819034572687620056135692836153639 : Int) * 821968088482 + (1 : Int) * 15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520) * (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) = (-4653981706463666183085889049983499629400140150841979927601907533323938638316412135996330303724528074424869723521453772271072979530284039492911938853935786279 : Int) * 15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 * 821968088482 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) + ((q11EdgeS005G004082P05LogUp - q11EdgeS005G004082P05LogDown) / q11EdgeS005G004082P05LogDown)) = N3.frac (-4653981706463666183085889049983499629400140150841979927601907533323938638316412135996330303724528074424869723521453772271072979530284039492911938853935786279) (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G004082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4653981706463666183085889049983499629400140150841979927601907533323938638316412135996330303724528074424869723521453772271072979530284039492911938853935786279 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520) * (1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 : Int) = (613653302382972921401554827229991459747204961716066496110779940312472927377473073321493993943675052482093452461236037125048129578597613044710387542682875715384639677498761 : Int) * 15997472498555413058582883179372762644560658641121285947362500301873700573594249516343705012036239463223894877762235304449680542240624773250081857746784747520 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) + ((q11EdgeS005G004082P05LogUp - q11EdgeS005G004082P05LogDown) / q11EdgeS005G004082P05LogDown)) + ((q11EdgeS005G004082P05LogK : Rat) * L2.hi)) = N3.frac (613653302382972921401554827229991459747204961716066496110779940312472927377473073321493993943675052482093452461236037125048129578597613044710387542682875715384639677498761) (1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (442253667675 : Int) * 1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 ≤ (613653302306864968573214130044505312230853517256052127834303718061928488112618325092041852213987834579264590158081510222800938775153595419814351904008125758943706272791159 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (613653302306864968573214130044505312230853517256052127834303718061928488112618325092041852213987834579264590158081510222800938775153595419814351904008125758943706272791159 : Int) * 1099511627776 < ((442253667675 : Int)+1) * 1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) + ((q11EdgeS005G004082P05LogK : Rat) * L2.lo))) = N3.frac (442253667675) 1099511627776 := root129_rdn_cert (442253667675 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((442253667731 : Int)-1) * 1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 < (613653302382972921401554827229991459747204961716066496110779940312472927377473073321493993943675052482093452461236037125048129578597613044710387542682875715384639677498761 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (613653302382972921401554827229991459747204961716066496110779940312472927377473073321493993943675052482093452461236037125048129578597613044710387542682875715384639677498761 : Int) * 1099511627776 ≤ (442253667731 : Int) * 1525637864928761773927963560044552101570192207443359942184686689555521066054749442705507756427406259844197738434051065869300893997251965832718072676352000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) + ((q11EdgeS005G004082P05LogUp - q11EdgeS005G004082P05LogDown) / q11EdgeS005G004082P05LogDown)) + ((q11EdgeS005G004082P05LogK : Rat) * L2.hi))) = N3.frac (442253667731) 1099511627776 := root129_rup_cert (442253667731 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G004082P05LogPositive.lo = N3.frac (442253667675) (1099511627776) := by simp only [q11EdgeS005G004082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G004082P05LogPositive.hi = N3.frac (442253667731) (1099511627776) := by simp only [q11EdgeS005G004082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (442253667675 : Int) * 1099511627776 = (442253667675 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) + ((q11EdgeS005G004082P05LogK : Rat) * L2.lo))) = q11EdgeS005G004082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (442253667731 : Int) * 1099511627776 = (442253667731 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G004082P05LogY * q11EdgeS005G004082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G004082P05LogY) * q11EdgeS005G004082P05LogP6) / ((1 : Rat) - (q11EdgeS005G004082P05LogY ^ 2))))) + ((q11EdgeS005G004082P05LogUp - q11EdgeS005G004082P05LogDown) / q11EdgeS005G004082P05LogDown)) + ((q11EdgeS005G004082P05LogK : Rat) * L2.hi))) = q11EdgeS005G004082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G004082P05LogValue : QI := ⟨((442253667675 : Rat) / 1099511627776), ((442253667731 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082P05LogValue_exact : logI q11EdgeS005G004082P05LogArgument = q11EdgeS005G004082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P05LogArgument q11EdgeS005G004082P05LogK q11EdgeS005G004082P05LogPositive q11EdgeS005G004082P05LogValue q11EdgeS005G004082P05LogK_exact q11EdgeS005G004082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P05LogArgument = N3.frac (106487749523313479538669865394454742597289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71222058652344210483534512221833006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 71222058652344210483534512221833006250000 < (106487749523313479538669865394454742597289 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P05LogPositive.lo = N3.frac (442253667675) (1099511627776) := by simp only [q11EdgeS005G004082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P05LogPositive.hi = N3.frac (442253667731) (1099511627776) := by simp only [q11EdgeS005G004082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P05LogValue.lo = N3.frac (442253667675) (1099511627776) := by simp only [q11EdgeS005G004082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P05LogValue.hi = N3.frac (442253667731) (1099511627776) := by simp only [q11EdgeS005G004082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (442253667675 : Int) * 1099511627776 = (442253667675 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P05LogPositive.lo = q11EdgeS005G004082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (442253667731 : Int) * 1099511627776 = (442253667731 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P05LogPositive.hi = q11EdgeS005G004082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P05AtanMagnitude : Rat := ((9682222887915095809 : Rat) / 23159438393750000000)
def q11EdgeS005G004082P05AtanReduced : Rat := ((9682222887915095809 : Rat) / 23159438393750000000)
def q11EdgeS005G004082P05AtanRatio : Rat := ((-3794992617919808382 : Rat) / 56001099675415095809)
def q11EdgeS005G004082P05AtanDown : Rat := ((-37254969411 : Rat) / 549755813888)
def q11EdgeS005G004082P05AtanUp : Rat := ((-74509938821 : Rat) / 1099511627776)
def q11EdgeS005G004082P05AtanIndex : Nat := 2
theorem q11EdgeS005G004082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P05AtanArgument = q11EdgeS005G004082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P05AtanArgument = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23159438393750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 23159438393750000000 ≤ (9682222887915095809 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P05AtanMagnitude = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9682222887915095809 : Int) * 23159438393750000000 = (9682222887915095809 : Int) * 23159438393750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P05AtanArgument = q11EdgeS005G004082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P05AtanMagnitude = q11EdgeS005G004082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P05AtanMagnitude = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (23159438393750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (9682222887915095809 : Int) * 1 ≤ (1 : Int) * 23159438393750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P05AtanReduced = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9682222887915095809 : Int) * 23159438393750000000 = (9682222887915095809 : Int) * 23159438393750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P05AtanMagnitude = q11EdgeS005G004082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P05AtanIndex_exact : atIdx q11EdgeS005G004082P05AtanReduced = q11EdgeS005G004082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P05AtanReduced = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (23159438393750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 23159438393750000000 ≤ (9682222887915095809 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (23159438393750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 23159438393750000000 ≤ (9682222887915095809 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (23159438393750000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9682222887915095809 : Int) * 8 < (5 : Int) * 23159438393750000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G004082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G004082P05AtanIndex]
theorem q11EdgeS005G004082P05AtanRatio_exact : (q11EdgeS005G004082P05AtanReduced - (q11EdgeS005G004082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P05AtanReduced * ((q11EdgeS005G004082P05AtanIndex : Rat) / 4)) = q11EdgeS005G004082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P05AtanReduced = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G004082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G004082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9682222887915095809 : Int) * 2 - (1 : Int) * 23159438393750000000) * (23159438393750000000 : Int) = (-1897496308959904191 : Int) * 23159438393750000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P05AtanReduced - ((q11EdgeS005G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1897496308959904191) (23159438393750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (46318876787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9682222887915095809 : Int) * (1 : Int) * (46318876787500000000 : Int) = (9682222887915095809 : Int) * 23159438393750000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P05AtanReduced * ((q11EdgeS005G004082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (9682222887915095809) (46318876787500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (46318876787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46318876787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 46318876787500000000 + (9682222887915095809 : Int) * 1) * (46318876787500000000 : Int) = (56001099675415095809 : Int) * 1 * 46318876787500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P05AtanReduced * ((q11EdgeS005G004082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (56001099675415095809) (46318876787500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23159438393750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (46318876787500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56001099675415095809 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56001099675415095809 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1897496308959904191 : Int) * 46318876787500000000 * (56001099675415095809 : Int) = (-3794992617919808382 : Int) * 23159438393750000000 * (56001099675415095809 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P05AtanReduced - ((q11EdgeS005G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P05AtanReduced * ((q11EdgeS005G004082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3794992617919808382) (56001099675415095809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P05AtanRatio = N3.frac (-3794992617919808382) (56001099675415095809) := by simp only [q11EdgeS005G004082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (56001099675415095809 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (56001099675415095809 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-3794992617919808382 : Int) * 56001099675415095809 = (-3794992617919808382 : Int) * 56001099675415095809 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P05AtanReduced - ((q11EdgeS005G004082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P05AtanReduced * ((q11EdgeS005G004082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P05AtanDown_exact : rdn q11EdgeS005G004082P05AtanRatio = q11EdgeS005G004082P05AtanDown := by
  have hBridge1 : q11EdgeS005G004082P05AtanRatio = N3.frac (-3794992617919808382) (56001099675415095809) := by simp only [q11EdgeS005G004082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (56001099675415095809 : Nat) := by decide +kernel
  have hInt3 : (-74509938822 : Int) * 56001099675415095809 ≤ (-3794992617919808382 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3794992617919808382 : Int) * 1099511627776 < ((-74509938822 : Int)+1) * 56001099675415095809 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P05AtanRatio) = N3.frac (-74509938822) 1099511627776 := root129_rdn_cert (-74509938822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-74509938822 : Int) * 549755813888 = (-37254969411 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P05AtanRatio) = q11EdgeS005G004082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P05AtanUp_exact : rup q11EdgeS005G004082P05AtanRatio = q11EdgeS005G004082P05AtanUp := by
  have hBridge1 : q11EdgeS005G004082P05AtanRatio = N3.frac (-3794992617919808382) (56001099675415095809) := by simp only [q11EdgeS005G004082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (56001099675415095809 : Nat) := by decide +kernel
  have hInt3 : ((-74509938821 : Int)-1) * 56001099675415095809 < (-3794992617919808382 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-3794992617919808382 : Int) * 1099511627776 ≤ (-74509938821 : Int) * 56001099675415095809 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P05AtanRatio) = N3.frac (-74509938821) 1099511627776 := root129_rup_cert (-74509938821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P05AtanUp = N3.frac (-74509938821) (1099511627776) := by simp only [q11EdgeS005G004082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-74509938821 : Int) * 1099511627776 = (-74509938821 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P05AtanRatio) = q11EdgeS005G004082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P05AtanH0 : Rat := ((88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423 : Rat) / (35 * 2 ^ 390))
def q11EdgeS005G004082P05AtanH1 : Rat := ((291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731 : Rat) / (105 * 2 ^ 312))
def q11EdgeS005G004082P05AtanH2 : Rat := ((192617257717699242942679212534123393148762041732927039380554123284865183 : Rat) / (35 * 2 ^ 234))
def q11EdgeS005G004082P05AtanH3 : Rat := ((91018818360085333367458584839923254982609444101 : Rat) / (7 * 2 ^ 156))
def q11EdgeS005G004082P05AtanH4 : Rat := ((301095873566172665387245 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G004082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P05AtanP1 : Rat := ((1387932745814545686921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G004082P05AtanP2 : Rat := ((1926357306904304288015832932371603750460241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G004082P05AtanP3 : Rat := ((2673654386391604538588739757581381817451179019044601875244207961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G004082P05AtanP4 : Rat := ((3710852473863603980950622271222708104542933469445131597588869276269341063219321778081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G004082P05AtanP5 : Rat := ((5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G004082P05AtanP6 : Rat := ((7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G004082P05AtanH6_exact : hsum (-q11EdgeS005G004082P05AtanDown ^ 2) 6 0 = q11EdgeS005G004082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge8 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (-1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P05AtanH5_exact : hsum (-q11EdgeS005G004082P05AtanDown ^ 2) 5 1 = q11EdgeS005G004082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge8 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (-1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1387932745814545686921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH6)) = q11EdgeS005G004082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P05AtanDown ^ 2) 5 0 q11EdgeS005G004082P05AtanH6 q11EdgeS005G004082P05AtanH5 q11EdgeS005G004082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bee116df7cdd8e79 : q11EdgeS005G004082P05AtanH4 = N3.frac (301095873566172665387245) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanH4_exact : hsum (-q11EdgeS005G004082P05AtanDown ^ 2) 4 2 = q11EdgeS005G004082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge8 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (-1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P05AtanH4 = N3.frac (301095873566172665387245) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bee116df7cdd8e79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1387932745814545686921 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-126175704164958698811 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH5) = N3.frac (-126175704164958698811) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-126175704164958698811 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301095873566172665387245 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH5)) = N3.frac (301095873566172665387245) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301095873566172665387245 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301095873566172665387245 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH5)) = q11EdgeS005G004082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P05AtanDown ^ 2) 4 1 q11EdgeS005G004082P05AtanH5 q11EdgeS005G004082P05AtanH4 q11EdgeS005G004082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_80f557f87911f91d : q11EdgeS005G004082P05AtanH3 = N3.frac (91018818360085333367458584839923254982609444101) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanH3_exact : hsum (-q11EdgeS005G004082P05AtanDown ^ 2) 3 3 = q11EdgeS005G004082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge8 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (-1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P05AtanH3 = N3.frac (91018818360085333367458584839923254982609444101) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80f557f87911f91d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P05AtanH4 = N3.frac (301095873566172665387245) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bee116df7cdd8e79
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1387932745814545686921 : Int) * (301095873566172665387245 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-46433424728014145753102457834919106555191405 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH4) = N3.frac (-46433424728014145753102457834919106555191405) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-46433424728014145753102457834919106555191405 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91018818360085333367458584839923254982609444101 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH4)) = N3.frac (91018818360085333367458584839923254982609444101) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91018818360085333367458584839923254982609444101 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91018818360085333367458584839923254982609444101 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH4)) = q11EdgeS005G004082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P05AtanDown ^ 2) 3 2 q11EdgeS005G004082P05AtanH4 q11EdgeS005G004082P05AtanH3 q11EdgeS005G004082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c0ed0cb5d391eecb : q11EdgeS005G004082P05AtanH2 = N3.frac (192617257717699242942679212534123393148762041732927039380554123284865183) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanH2_exact : hsum (-q11EdgeS005G004082P05AtanDown ^ 2) 2 4 = q11EdgeS005G004082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge8 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (-1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P05AtanH2 = N3.frac (192617257717699242942679212534123393148762041732927039380554123284865183) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c0ed0cb5d391eecb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P05AtanH3 = N3.frac (91018818360085333367458584839923254982609444101) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_80f557f87911f91d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1387932745814545686921 : Int) * (91018818360085333367458584839923254982609444101 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-126327998487308621098790321926663903973801897568756832799310996303021 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH3) = N3.frac (-126327998487308621098790321926663903973801897568756832799310996303021) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-126327998487308621098790321926663903973801897568756832799310996303021 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192617257717699242942679212534123393148762041732927039380554123284865183 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH3)) = N3.frac (192617257717699242942679212534123393148762041732927039380554123284865183) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192617257717699242942679212534123393148762041732927039380554123284865183 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192617257717699242942679212534123393148762041732927039380554123284865183 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH3)) = q11EdgeS005G004082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P05AtanDown ^ 2) 2 3 q11EdgeS005G004082P05AtanH3 q11EdgeS005G004082P05AtanH2 q11EdgeS005G004082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_80bfab65a2ce2a54 : q11EdgeS005G004082P05AtanH1 = N3.frac (291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanH1_exact : hsum (-q11EdgeS005G004082P05AtanDown ^ 2) 1 5 = q11EdgeS005G004082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge8 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (-1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P05AtanH1 = N3.frac (291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80bfab65a2ce2a54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P05AtanH2 = N3.frac (192617257717699242942679212534123393148762041732927039380554123284865183) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c0ed0cb5d391eecb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1387932745814545686921 : Int) * (192617257717699242942679212534123393148762041732927039380554123284865183 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-267339799395394301842357255649350587823430386359119705076293108468039627076806766449611371543 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH2) = N3.frac (-267339799395394301842357255649350587823430386359119705076293108468039627076806766449611371543) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-267339799395394301842357255649350587823430386359119705076293108468039627076806766449611371543 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH2)) = N3.frac (291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH2)) = q11EdgeS005G004082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P05AtanDown ^ 2) 1 4 q11EdgeS005G004082P05AtanH2 q11EdgeS005G004082P05AtanH1 q11EdgeS005G004082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5f8646572d9b224a : q11EdgeS005G004082P05AtanH0 = N3.frac (88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanH0_exact : hsum (-q11EdgeS005G004082P05AtanDown ^ 2) 0 6 = q11EdgeS005G004082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge8 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (-1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P05AtanH0 = N3.frac (88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5f8646572d9b224a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P05AtanH1 = N3.frac (291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_80bfab65a2ce2a54
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-1387932745814545686921 : Int) * (291227458169125742421917302123420401404868217756871261775968215494039984252841529899103013708731 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-134734708557755145298147316718079315191612388206315336278194950684821495661086157665844148590784357139904857403402417 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH1) = N3.frac (-134734708557755145298147316718079315191612388206315336278194950684821495661086157665844148590784357139904857403402417) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-134734708557755145298147316718079315191612388206315336278194950684821495661086157665844148590784357139904857403402417 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH1)) = N3.frac (88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P05AtanDown ^ 2)) * q11EdgeS005G004082P05AtanH1)) = q11EdgeS005G004082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P05AtanDown ^ 2) 0 5 q11EdgeS005G004082P05AtanH1 q11EdgeS005G004082P05AtanH0 q11EdgeS005G004082P05AtanH1_exact hBridge33
theorem q11EdgeS005G004082P05AtanP0_exact : (q11EdgeS005G004082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0cdff7eae9dcdb57 : q11EdgeS005G004082P05AtanP1 = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanP1_exact : (q11EdgeS005G004082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P05AtanP1 = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0cdff7eae9dcdb57
  have hBridge2 : q11EdgeS005G004082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge10 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1387932745814545686921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P05AtanP0 * (q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1387932745814545686921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1387932745814545686921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P05AtanP0 * (q11EdgeS005G004082P05AtanDown ^ 2)) = q11EdgeS005G004082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05AtanDown ^ 2) 0 q11EdgeS005G004082P05AtanP0 q11EdgeS005G004082P05AtanP1 q11EdgeS005G004082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_22118c6f79e51eeb : q11EdgeS005G004082P05AtanP2 = N3.frac (1926357306904304288015832932371603750460241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanP2_exact : (q11EdgeS005G004082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P05AtanP2 = N3.frac (1926357306904304288015832932371603750460241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_22118c6f79e51eeb
  have hBridge2 : q11EdgeS005G004082P05AtanP1 = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0cdff7eae9dcdb57
  have hBridge3 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge10 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1387932745814545686921 : Int) * (1387932745814545686921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1926357306904304288015832932371603750460241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P05AtanP1 * (q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (1926357306904304288015832932371603750460241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1926357306904304288015832932371603750460241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1926357306904304288015832932371603750460241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P05AtanP1 * (q11EdgeS005G004082P05AtanDown ^ 2)) = q11EdgeS005G004082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05AtanDown ^ 2) 1 q11EdgeS005G004082P05AtanP1 q11EdgeS005G004082P05AtanP2 q11EdgeS005G004082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68b79153beb48ff3 : q11EdgeS005G004082P05AtanP3 = N3.frac (2673654386391604538588739757581381817451179019044601875244207961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanP3_exact : (q11EdgeS005G004082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P05AtanP3 = N3.frac (2673654386391604538588739757581381817451179019044601875244207961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68b79153beb48ff3
  have hBridge2 : q11EdgeS005G004082P05AtanP2 = N3.frac (1926357306904304288015832932371603750460241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_22118c6f79e51eeb
  have hBridge3 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge10 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1926357306904304288015832932371603750460241 : Int) * (1387932745814545686921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2673654386391604538588739757581381817451179019044601875244207961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P05AtanP2 * (q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (2673654386391604538588739757581381817451179019044601875244207961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2673654386391604538588739757581381817451179019044601875244207961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2673654386391604538588739757581381817451179019044601875244207961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P05AtanP2 * (q11EdgeS005G004082P05AtanDown ^ 2)) = q11EdgeS005G004082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05AtanDown ^ 2) 2 q11EdgeS005G004082P05AtanP2 q11EdgeS005G004082P05AtanP3 q11EdgeS005G004082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_286662b748443f9b : q11EdgeS005G004082P05AtanP4 = N3.frac (3710852473863603980950622271222708104542933469445131597588869276269341063219321778081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanP4_exact : (q11EdgeS005G004082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P05AtanP4 = N3.frac (3710852473863603980950622271222708104542933469445131597588869276269341063219321778081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_286662b748443f9b
  have hBridge2 : q11EdgeS005G004082P05AtanP3 = N3.frac (2673654386391604538588739757581381817451179019044601875244207961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68b79153beb48ff3
  have hBridge3 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge10 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2673654386391604538588739757581381817451179019044601875244207961 : Int) * (1387932745814545686921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3710852473863603980950622271222708104542933469445131597588869276269341063219321778081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P05AtanP3 * (q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (3710852473863603980950622271222708104542933469445131597588869276269341063219321778081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3710852473863603980950622271222708104542933469445131597588869276269341063219321778081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3710852473863603980950622271222708104542933469445131597588869276269341063219321778081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P05AtanP3 * (q11EdgeS005G004082P05AtanDown ^ 2)) = q11EdgeS005G004082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05AtanDown ^ 2) 3 q11EdgeS005G004082P05AtanP3 q11EdgeS005G004082P05AtanP4 q11EdgeS005G004082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c623e8ce790b5ff : q11EdgeS005G004082P05AtanP5 = N3.frac (5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanP5_exact : (q11EdgeS005G004082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P05AtanP5 = N3.frac (5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c623e8ce790b5ff
  have hBridge2 : q11EdgeS005G004082P05AtanP4 = N3.frac (3710852473863603980950622271222708104542933469445131597588869276269341063219321778081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_286662b748443f9b
  have hBridge3 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge10 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3710852473863603980950622271222708104542933469445131597588869276269341063219321778081 : Int) * (1387932745814545686921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P05AtanP4 * (q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P05AtanP4 * (q11EdgeS005G004082P05AtanDown ^ 2)) = q11EdgeS005G004082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05AtanDown ^ 2) 4 q11EdgeS005G004082P05AtanP4 q11EdgeS005G004082P05AtanP5 q11EdgeS005G004082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_285bdcc834e3ce3a : q11EdgeS005G004082P05AtanP6 = N3.frac (7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanP6_exact : (q11EdgeS005G004082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P05AtanP6 = N3.frac (7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_285bdcc834e3ce3a
  have hBridge2 : q11EdgeS005G004082P05AtanP5 = N3.frac (5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c623e8ce790b5ff
  have hBridge3 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37254969411 : Int) * (-37254969411 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1387932745814545686921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P05AtanDown ^ 2) = (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanDown) := pow_two q11EdgeS005G004082P05AtanDown
  have hBridge10 : (q11EdgeS005G004082P05AtanDown ^ 2) = N3.frac (1387932745814545686921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5150413663362211506259446381880402582367522564188152748733341197935937573197694353042258107751723266178601 : Int) * (1387932745814545686921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P05AtanP5 * (q11EdgeS005G004082P05AtanDown ^ 2)) = N3.frac (7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P05AtanP5 * (q11EdgeS005G004082P05AtanDown ^ 2)) = q11EdgeS005G004082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P05AtanDown ^ 2) 5 q11EdgeS005G004082P05AtanP5 q11EdgeS005G004082P05AtanP6 q11EdgeS005G004082P05AtanP5_exact hBridge19
def q11EdgeS005G004082P05AtanSeries : QI := ⟨((-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001 : Rat) / (455 * 2 ^ 507)), ((-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS005G004082P05AtanShifted : QI := ⟨((7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Rat) / (43392181396484375 * 2 ^ 507)), ((1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS005G004082P05AtanPositive : QI := ⟨((7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Rat) / (43392181396484375 * 2 ^ 507)), ((1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS005G004082P05AtanValue : QI := ⟨((217694871081 : Rat) / 549755813888), ((108847435541 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7ebbc8ab1d561fc8 : q11EdgeS005G004082P05AtanSeries.lo = N3.frac (-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_463cc4912c7b9756 : q11EdgeS005G004082P05AtanSeries.hi = N3.frac (-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanSeries_exact : atser q11EdgeS005G004082P05AtanRatio = q11EdgeS005G004082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P05AtanRatio q11EdgeS005G004082P05AtanDown q11EdgeS005G004082P05AtanUp q11EdgeS005G004082P05AtanH0 q11EdgeS005G004082P05AtanP6 q11EdgeS005G004082P05AtanSeries
    q11EdgeS005G004082P05AtanDown_exact q11EdgeS005G004082P05AtanUp_exact q11EdgeS005G004082P05AtanH0_exact q11EdgeS005G004082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P05AtanDown = N3.frac (-37254969411) (549755813888) := by simp only [q11EdgeS005G004082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P05AtanUp = N3.frac (-74509938821) (1099511627776) := by simp only [q11EdgeS005G004082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P05AtanH0 = N3.frac (88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5f8646572d9b224a
  have hBridge7 : q11EdgeS005G004082P05AtanP6 = N3.frac (7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_285bdcc834e3ce3a
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-37254969411 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-37254969411 : Int) * (88125759171365878290206902507603615608187003577636285199925982274825595272492665611902112262351426678266941840883865423 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (-3283122462250388502790807133781831894396008979452587368806914489112755747236580467093264789860190407831044256774644435537305575853 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanH0) = N3.frac (-3283122462250388502790807133781831894396008979452587368806914489112755747236580467093264789860190407831044256774644435537305575853) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G004082P05AtanDown) = N3.frac (37254969411) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-37254969411) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (37254969411 : Int) * (7148427777871067380503934720783376262224384800485677490556367717279887888845111649001430061822563867827240408960691278215777521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (266314458201329317962593985787925508606472970560387252854288720678530119424434002600428045648455455805497688468373683871343282202436410131 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G004082P05AtanDown) * q11EdgeS005G004082P05AtanP6) = N3.frac (266314458201329317962593985787925508606472970560387252854288720678530119424434002600428045648455455805497688468373683871343282202436410131) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (266314458201329317962593985787925508606472970560387252854288720678530119424434002600428045648455455805497688468373683871343282202436410131 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (266314458201329317962593985787925508606472970560387252854288720678530119424434002600428045648455455805497688468373683871343282202436410131 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G004082P05AtanDown) * q11EdgeS005G004082P05AtanP6) / (13 : Rat)) = N3.frac (266314458201329317962593985787925508606472970560387252854288720678530119424434002600428045648455455805497688468373683871343282202436410131) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-3283122462250388502790807133781831894396008979452587368806914489112755747236580467093264789860190407831044256774644435537305575853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (266314458201329317962593985787925508606472970560387252854288720678530119424434002600428045648455455805497688468373683871343282202436410131 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanH0) - (((-q11EdgeS005G004082P05AtanDown) * q11EdgeS005G004082P05AtanP6) / (13 : Rat))) = N3.frac (-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-3283122462250388502790807133781831894396008979452587368806914489112755747236580467093264789860190407831044256774644435537305575853 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (266314458201329317962593985787925508606472970560387252854288720678530119424434002600428045648455455805497688468373683871343282202436410131 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-12899417419106554327013644380370671015556218105395664912416080426301612837369770630418485444885560775665035904035020080997377762578232574799750037431241831 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanH0) + (((-q11EdgeS005G004082P05AtanDown) * q11EdgeS005G004082P05AtanP6) / (13 : Rat))) = N3.frac (-12899417419106554327013644380370671015556218105395664912416080426301612837369770630418485444885560775665035904035020080997377762578232574799750037431241831) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-74509938821 : Int) * 549755813888 - (-37254969411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G004082P05AtanUp - q11EdgeS005G004082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-12899417419106554327013644380370671015556218105395664912416080426301612837369770630418485444885560775665035904035020080997377762578232574799750037431241831 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanH0) + (((-q11EdgeS005G004082P05AtanDown) * q11EdgeS005G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P05AtanUp - q11EdgeS005G004082P05AtanDown)) = N3.frac (-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G004082P05AtanSeries.lo = N3.frac (-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ebbc8ab1d561fc8
  have hBridge53 : q11EdgeS005G004082P05AtanSeries.hi = N3.frac (-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_463cc4912c7b9756
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanH0) - (((-q11EdgeS005G004082P05AtanDown) * q11EdgeS005G004082P05AtanP6) / (13 : Rat))) = q11EdgeS005G004082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G004082P05AtanDown * q11EdgeS005G004082P05AtanH0) + (((-q11EdgeS005G004082P05AtanDown) * q11EdgeS005G004082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P05AtanUp - q11EdgeS005G004082P05AtanDown)) = q11EdgeS005G004082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6408b4a3943406bc : q11EdgeS005G004082P05AtanShifted.lo = N3.frac (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1744fc59b230b842 : q11EdgeS005G004082P05AtanShifted.hi = N3.frac (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanShifted_exact : atanS q11EdgeS005G004082P05AtanReduced = q11EdgeS005G004082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P05AtanReduced q11EdgeS005G004082P05AtanRatio q11EdgeS005G004082P05AtanIndex q11EdgeS005G004082P05AtanSeries q11EdgeS005G004082P05AtanShifted
    q11EdgeS005G004082P05AtanIndex_exact q11EdgeS005G004082P05AtanRatio_exact q11EdgeS005G004082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P05AtanSeries.lo = N3.frac (-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ebbc8ab1d561fc8
  have hBridge9 : q11EdgeS005G004082P05AtanSeries.hi = N3.frac (-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_463cc4912c7b9756
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((463647609000806116214 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (-12899417419106572969025718473422928397135223260181267365524019653409312637580218127526845155265742805628231295916926465835570548736103568829504207979951001 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Int) * 1000000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G004082P05AtanSeries.lo) = N3.frac (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((463647609000806116215 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (-12899417418933166193420654089198963649887774420200888038037105588210680657605421980374174732342257641278574863156391998275180495315362844705258317483199591 : Int) * 1000000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Int) * 1000000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G004082P05AtanSeries.hi) = N3.frac (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082P05AtanShifted.lo = N3.frac (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6408b4a3943406bc
  have hBridge21 : q11EdgeS005G004082P05AtanShifted.hi = N3.frac (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1744fc59b230b842
  have hInt22 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G004082P05AtanSeries.lo) = q11EdgeS005G004082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt27 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt28 : (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G004082P05AtanSeries.hi) = q11EdgeS005G004082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c4eb325ea62b5c3d : q11EdgeS005G004082P05AtanPositive.lo = N3.frac (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bce0886ac2ff578e : q11EdgeS005G004082P05AtanPositive.hi = N3.frac (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P05AtanPositive_exact : atanP q11EdgeS005G004082P05AtanMagnitude = q11EdgeS005G004082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P05AtanMagnitude q11EdgeS005G004082P05AtanReduced q11EdgeS005G004082P05AtanShifted q11EdgeS005G004082P05AtanPositive
    q11EdgeS005G004082P05AtanReduced_exact q11EdgeS005G004082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P05AtanMagnitude = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (23159438393750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (9682222887915095809 : Int) * 1 ≤ (1 : Int) * 23159438393750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P05AtanShifted.lo = N3.frac (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6408b4a3943406bc
  have hBridge10 : q11EdgeS005G004082P05AtanShifted.hi = N3.frac (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1744fc59b230b842
  have hBridge11 : q11EdgeS005G004082P05AtanPositive.lo = N3.frac (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4eb325ea62b5c3d
  have hBridge12 : q11EdgeS005G004082P05AtanPositive.hi = N3.frac (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bce0886ac2ff578e
  have hInt13 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt15 : (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P05AtanShifted.lo = q11EdgeS005G004082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt19 : (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P05AtanShifted.hi = q11EdgeS005G004082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P05AtanValue_exact : atanI q11EdgeS005G004082P05AtanArgument = q11EdgeS005G004082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P05AtanArgument q11EdgeS005G004082P05AtanMagnitude q11EdgeS005G004082P05AtanPositive q11EdgeS005G004082P05AtanValue
    q11EdgeS005G004082P05AtanMagnitude_exact q11EdgeS005G004082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P05AtanArgument = N3.frac (9682222887915095809) (23159438393750000000) := by simp only [q11EdgeS005G004082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23159438393750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 23159438393750000000 ≤ (9682222887915095809 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P05AtanPositive.lo = N3.frac (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4eb325ea62b5c3d
  have hBridge10 : q11EdgeS005G004082P05AtanPositive.hi = N3.frac (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bce0886ac2ff578e
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (435389742162 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) ≤ (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2557946998298529653616308491932171901428372100206575514168559208233093628663147455571671369793404804987181230961087543376778326339199335533852098120192115890832367681536 rfl
  have hInt13 : (7199422338392910767304328203362724032665605582599209241915015288649296986180085444676922868217005465428154742387460099143425390018608184506754177030439842819767538563511 : Int) * 1099511627776 < ((435389742162 : Int)+1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15623116558741809101950113774383228663251463482674216468435170924625071378223167516008991374448372435047650815889984628366310684016975638089981886903807884109167632318463 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P05AtanPositive.lo) = N3.frac (435389742162) 1099511627776 := root129_rdn_cert (435389742162 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((435389742164 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 511980354986816171910605519323631589360035387181243881710841426187358138920197674557324203728611120477904766772851659195268825703529895663470725818881537254911882821631 rfl
  have hInt17 : (1439884467681889625228209288690959037828840587648756084492012062283848427565040508056756591603493511955146521653639387795772970419804587925593669564374707442040090915957 : Int) * 1099511627776 ≤ (435389742164 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3124232356421251579202678933939448523575931729394914514809904600384274862457065319758808345119744327529061642597362775153348976367705099061296071185918462745088117178368 rfl
  have hBridge18 : (rup q11EdgeS005G004082P05AtanPositive.hi) = N3.frac (435389742164) 1099511627776 := root129_rup_cert (435389742164 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P05AtanValue.lo = N3.frac (217694871081) (549755813888) := by simp only [q11EdgeS005G004082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P05AtanValue.hi = N3.frac (108847435541) (274877906944) := by simp only [q11EdgeS005G004082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (435389742162 : Int) * 549755813888 = (217694871081 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P05AtanPositive.lo) = q11EdgeS005G004082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (435389742164 : Int) * 274877906944 = (108847435541 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P05AtanPositive.hi) = q11EdgeS005G004082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P05 : EV := ⟨⟨((76899930789 : Rat) / 1099511627776), ((76899930805 : Rat) / 1099511627776)⟩, ⟨((442253667675 : Rat) / 2199023255552), ((442253667731 : Rat) / 2199023255552)⟩, ⟨((217694871081 : Rat) / 549755813888), ((108847435541 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G004082P05AtU_exact : edge q11EdgeS005G004082P05U q11EdgeS005G004082Y = q11EdgeS005G004082P05 := by
  refine q11Edge082_exact q11EdgeS005G004082P05U q11EdgeS005G004082Y q11EdgeS005G004082P05LogArgument q11EdgeS005G004082P05AtanArgument q11EdgeS005G004082P05LogValue q11EdgeS005G004082P05AtanValue q11EdgeS005G004082P05
    q11EdgeS005G004082P05LogArgument_exact q11EdgeS005G004082P05AtanArgument_exact q11EdgeS005G004082P05LogValue_exact q11EdgeS005G004082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P05U = N3.frac (125868897542896245517) (266874612228934602500) := by simp only [q11EdgeS005G004082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (266874612228934602500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 266874612228934602500 ≤ (125868897542896245517 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P05LogValue.lo = N3.frac (442253667675) (1099511627776) := by simp only [q11EdgeS005G004082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P05LogValue.hi = N3.frac (442253667731) (1099511627776) := by simp only [q11EdgeS005G004082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (442253667675 : Int) * (2199023255552 : Int) = (442253667675 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.lo) = N3.frac (442253667675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (442253667731 : Int) * (2199023255552 : Int) = (442253667731 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.hi) = N3.frac (442253667731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P05AtanValue.lo = N3.frac (217694871081) (549755813888) := by simp only [q11EdgeS005G004082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P05AtanValue.hi = N3.frac (108847435541) (274877906944) := by simp only [q11EdgeS005G004082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((442253667675 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1756769587877 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1756769587877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (125868897542896245517 : Int) * (-1756769587877 : Int) * (586863478607849360722053038080000 : Int) = (-221122651262966175165870698797409 : Int) * 266874612228934602500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.lo) - (1 : Rat))) = N3.frac (-221122651262966175165870698797409) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (217694871081 : Int) * (1833948370649529252256415744 : Int) = (819274780258312294498359375 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P05AtanValue.lo) = N3.frac (819274780258312294498359375) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-221122651262966175165870698797409 : Int) * 1833948370649529252256415744 + (819274780258312294498359375 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (41045278419693759073604301202591 : Int) * 586863478607849360722053038080000 * 1833948370649529252256415744 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P05AtanValue.lo)) = N3.frac (41045278419693759073604301202591) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((442253667731 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1756769587821 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1756769587821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (125868897542896245517 : Int) * (-1756769587821 : Int) * (586863478607849360722053038080000 : Int) = (-221122651255917516903468509048457 : Int) * 266874612228934602500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.hi) - (1 : Rat))) = N3.frac (-221122651255917516903468509048457) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (916974185324764626128207872 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (108847435541 : Int) * (916974185324764626128207872 : Int) = (409637390131037851618671875 : Int) * 106749844891573841 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P05AtanValue.hi) = N3.frac (409637390131037851618671875) (916974185324764626128207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (916974185324764626128207872 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-221122651255917516903468509048457 : Int) * 916974185324764626128207872 + (409637390131037851618671875 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (41045278427946708132481490951543 : Int) * 586863478607849360722053038080000 * 916974185324764626128207872 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P05AtanValue.hi)) = N3.frac (41045278427946708132481490951543) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt79 : (76899930789 : Int) * 586863478607849360722053038080000 ≤ (41045278419693759073604301202591 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (41045278419693759073604301202591 : Int) * 1099511627776 < ((76899930789 : Int)+1) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P05AtanValue.lo))) = N3.frac (76899930789) 1099511627776 := root129_rdn_cert (76899930789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt83 : ((76899930805 : Int)-1) * 586863478607849360722053038080000 < (41045278427946708132481490951543 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (41045278427946708132481490951543 : Int) * 1099511627776 ≤ (76899930805 : Int) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P05AtanValue.hi))) = N3.frac (76899930805) 1099511627776 := root129_rup_cert (76899930805 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P05.g.lo = N3.frac (76899930789) (1099511627776) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (76899930789 : Int) * 1099511627776 = (76899930789 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P05AtanValue.lo))) = q11EdgeS005G004082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P05.g.hi = N3.frac (76899930805) (1099511627776) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (76899930805 : Int) * 1099511627776 = (76899930805 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P05AtanValue.hi))) = q11EdgeS005G004082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P05.l.lo = N3.frac (442253667675) (2199023255552) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (442253667675 : Int) * 2199023255552 = (442253667675 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.lo) = q11EdgeS005G004082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P05.l.hi = N3.frac (442253667731) (2199023255552) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (442253667731 : Int) * 2199023255552 = (442253667731 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P05LogValue.hi) = q11EdgeS005G004082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P05.a.lo = N3.frac (217694871081) (549755813888) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (217694871081 : Int) * 549755813888 = (217694871081 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P05AtanValue.lo = q11EdgeS005G004082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P05.a.hi = N3.frac (108847435541) (274877906944) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (108847435541 : Int) * 274877906944 = (108847435541 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P05AtanValue.hi = q11EdgeS005G004082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P05_exact : edge (q11EdgeS005G004082X - pinnedEdge 5) q11EdgeS005G004082Y = q11EdgeS005G004082P05 := by
  rw [q11EdgeS005G004082P05U_exact]
  exact q11EdgeS005G004082P05AtU_exact

end Li2Lean.P0.Q11Data
end
