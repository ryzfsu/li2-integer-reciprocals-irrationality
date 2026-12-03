/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G021.Coordinates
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

def q11EdgeS005G021082P07U : Rat := ((-2544876746087345188933 : Rat) / 3248707454585433805625)
def q11EdgeS005G021082P07LogArgument : Rat := ((15075762816895784883937554748565741465678489 : Rat) / 10554100125478968452657781998268570281640625)
def q11EdgeS005G021082P07AtanArgument : Rat := ((-2544876746087345188933 : Rat) / 2932467419106250000000)
theorem q11EdgeS005G021082P07U_exact : q11EdgeS005G021082X - pinnedEdge 7 = q11EdgeS005G021082P07U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3248707454585433805625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 32 - (36 : Int) * 25989659636683470445000) * (3248707454585433805625 : Int) = (-2544876746087345188933 : Int) * 25989659636683470445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X - pinnedEdge 7) = N3.frac (-2544876746087345188933) (3248707454585433805625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082P07U = N3.frac (-2544876746087345188933) (3248707454585433805625) := by simp only [q11EdgeS005G021082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3248707454585433805625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3248707454585433805625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2544876746087345188933 : Int) * 3248707454585433805625 = (-2544876746087345188933 : Int) * 3248707454585433805625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X - pinnedEdge 7) = q11EdgeS005G021082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082P07LogArgument_exact : q11EdgeS005G021082P07U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082P07LogArgument := by
  have hBridge1 : q11EdgeS005G021082P07U = N3.frac (-2544876746087345188933) (3248707454585433805625) := by simp only [q11EdgeS005G021082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3248707454585433805625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3248707454585433805625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (10554100125478968452657781998268570281640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2544876746087345188933 : Int) * (-2544876746087345188933 : Int) * (10554100125478968452657781998268570281640625 : Int) = (6476397652776113996388765686065741465678489 : Int) * 3248707454585433805625 * 3248707454585433805625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P07U * q11EdgeS005G021082P07U) = N3.frac (6476397652776113996388765686065741465678489) (10554100125478968452657781998268570281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07U ^ 2) = (q11EdgeS005G021082P07U * q11EdgeS005G021082P07U) := pow_two q11EdgeS005G021082P07U
  have hBridge8 : (q11EdgeS005G021082P07U ^ 2) = N3.frac (6476397652776113996388765686065741465678489) (10554100125478968452657781998268570281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4691947870570000000 : Int) * (4691947870570000000 : Int) * (27018496321226159238803921915567539921 : Int) = (22014374820146357472124900000000000000 : Int) * 5197931927336694089 * 5197931927336694089 := by decide +kernel
  have hBridge14 : (q11EdgeS005G021082Y * q11EdgeS005G021082Y) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G021082Y ^ 2) = (q11EdgeS005G021082Y * q11EdgeS005G021082Y) := pow_two q11EdgeS005G021082Y
  have hBridge16 : (q11EdgeS005G021082Y ^ 2) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := hBridge15.trans hBridge14
  have hInt17 : (10554100125478968452657781998268570281640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10554100125478968452657781998268570281640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((6476397652776113996388765686065741465678489 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 10554100125478968452657781998268570281640625) * (10554100125478968452657781998268570281640625 : Int) = (15075762816895784883937554748565741465678489 : Int) * 10554100125478968452657781998268570281640625 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082P07U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (15075762816895784883937554748565741465678489) (10554100125478968452657781998268570281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082P07LogArgument = N3.frac (15075762816895784883937554748565741465678489) (10554100125478968452657781998268570281640625) := by simp only [q11EdgeS005G021082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (10554100125478968452657781998268570281640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10554100125478968452657781998268570281640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15075762816895784883937554748565741465678489 : Int) * 10554100125478968452657781998268570281640625 = (15075762816895784883937554748565741465678489 : Int) * 10554100125478968452657781998268570281640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082P07U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082P07AtanArgument_exact : q11EdgeS005G021082P07U / q11EdgeS005G021082Y = q11EdgeS005G021082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G021082P07U = N3.frac (-2544876746087345188933) (3248707454585433805625) := by simp only [q11EdgeS005G021082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3248707454585433805625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2544876746087345188933 : Int) * 5197931927336694089 * (2932467419106250000000 : Int) = (-2544876746087345188933 : Int) * 3248707454585433805625 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P07U / q11EdgeS005G021082Y) = N3.frac (-2544876746087345188933) (2932467419106250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082P07AtanArgument = N3.frac (-2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2544876746087345188933 : Int) * 2932467419106250000000 = (-2544876746087345188933 : Int) * 2932467419106250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P07U / q11EdgeS005G021082Y) = q11EdgeS005G021082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082P07LogK : Int := 1
def q11EdgeS005G021082P07LogDown : Rat := ((196321528099 : Rat) / 274877906944)
def q11EdgeS005G021082P07LogUp : Rat := ((785286112397 : Rat) / 1099511627776)
def q11EdgeS005G021082P07LogY : Rat := ((-78556378845 : Rat) / 471199435043)
theorem q11EdgeS005G021082P07LogK_exact : logRed q11EdgeS005G021082P07LogArgument = q11EdgeS005G021082P07LogK := by
  have hBridge1 : q11EdgeS005G021082P07LogArgument = N3.frac (15075762816895784883937554748565741465678489) (10554100125478968452657781998268570281640625) := by simp only [q11EdgeS005G021082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (10554100125478968452657781998268570281640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (2973742186292990473716131360156719395729284 : Int) * 15075762816895784883937554748565741465678489 + (-4247773978467509965430992293681950177302227 : Int) * 10554100125478968452657781998268570281640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082P07LogArgument.num = (15075762816895784883937554748565741465678489 : Int) ∧ q11EdgeS005G021082P07LogArgument.den = (10554100125478968452657781998268570281640625 : Nat) := N3.canonical hInt2 (2973742186292990473716131360156719395729284) (-4247773978467509965430992293681950177302227) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15075762816895784883937554748565741465678489 := by decide +kernel
  have hInt6 : (15075762816895784883937554748565741465678489 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 15075762816895784883937554748565741465678489 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 10554100125478968452657781998268570281640625 := by decide +kernel
  have hInt9 : (10554100125478968452657781998268570281640625 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 10554100125478968452657781998268570281640625 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (10554100125478968452657781998268570281640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (21108200250957936905315563996537140563281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15075762816895784883937554748565741465678489 : Int) * 1 * (21108200250957936905315563996537140563281250 : Int) = (15075762816895784883937554748565741465678489 : Int) * 10554100125478968452657781998268570281640625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P07LogArgument / pow2z (1 : Int)) = N3.frac (15075762816895784883937554748565741465678489) (21108200250957936905315563996537140563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (21108200250957936905315563996537140563281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (15075762816895784883937554748565741465678489 : Int) * 3 ≤ (4 : Int) * 21108200250957936905315563996537140563281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (21108200250957936905315563996537140563281250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 21108200250957936905315563996537140563281250 ≤ (15075762816895784883937554748565741465678489 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G021082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15075762816895784883937554748565741465678489 : Int) - (Nat.log2 10554100125478968452657781998268570281640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G021082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G021082P07LogDown_exact : rdn (q11EdgeS005G021082P07LogArgument / pow2z q11EdgeS005G021082P07LogK) = q11EdgeS005G021082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogArgument = N3.frac (15075762816895784883937554748565741465678489) (10554100125478968452657781998268570281640625) := by simp only [q11EdgeS005G021082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10554100125478968452657781998268570281640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21108200250957936905315563996537140563281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15075762816895784883937554748565741465678489 : Int) * 1 * (21108200250957936905315563996537140563281250 : Int) = (15075762816895784883937554748565741465678489 : Int) * 10554100125478968452657781998268570281640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P07LogArgument / pow2z q11EdgeS005G021082P07LogK) = N3.frac (15075762816895784883937554748565741465678489) (21108200250957936905315563996537140563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21108200250957936905315563996537140563281250 : Nat) := by decide +kernel
  have hInt17 : (785286112396 : Int) * 21108200250957936905315563996537140563281250 ≤ (15075762816895784883937554748565741465678489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15075762816895784883937554748565741465678489 : Int) * 1099511627776 < ((785286112396 : Int)+1) * 21108200250957936905315563996537140563281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082P07LogArgument / pow2z q11EdgeS005G021082P07LogK)) = N3.frac (785286112396) 1099511627776 := root129_rdn_cert (785286112396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P07LogDown = N3.frac (196321528099) (274877906944) := by simp only [q11EdgeS005G021082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (785286112396 : Int) * 274877906944 = (196321528099 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082P07LogArgument / pow2z q11EdgeS005G021082P07LogK)) = q11EdgeS005G021082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P07LogUp_exact : rup (q11EdgeS005G021082P07LogArgument / pow2z q11EdgeS005G021082P07LogK) = q11EdgeS005G021082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G021082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G021082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogArgument = N3.frac (15075762816895784883937554748565741465678489) (10554100125478968452657781998268570281640625) := by simp only [q11EdgeS005G021082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10554100125478968452657781998268570281640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21108200250957936905315563996537140563281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15075762816895784883937554748565741465678489 : Int) * 1 * (21108200250957936905315563996537140563281250 : Int) = (15075762816895784883937554748565741465678489 : Int) * 10554100125478968452657781998268570281640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P07LogArgument / pow2z q11EdgeS005G021082P07LogK) = N3.frac (15075762816895784883937554748565741465678489) (21108200250957936905315563996537140563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21108200250957936905315563996537140563281250 : Nat) := by decide +kernel
  have hInt17 : ((785286112397 : Int)-1) * 21108200250957936905315563996537140563281250 < (15075762816895784883937554748565741465678489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (15075762816895784883937554748565741465678489 : Int) * 1099511627776 ≤ (785286112397 : Int) * 21108200250957936905315563996537140563281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082P07LogArgument / pow2z q11EdgeS005G021082P07LogK)) = N3.frac (785286112397) 1099511627776 := root129_rup_cert (785286112397 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082P07LogUp = N3.frac (785286112397) (1099511627776) := by simp only [q11EdgeS005G021082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (785286112397 : Int) * 1099511627776 = (785286112397 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082P07LogArgument / pow2z q11EdgeS005G021082P07LogK)) = q11EdgeS005G021082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082P07LogY_exact : logCoordinate q11EdgeS005G021082P07LogDown = q11EdgeS005G021082P07LogY := by
  have hBridge1 : q11EdgeS005G021082P07LogDown = N3.frac (196321528099) (274877906944) := by simp only [q11EdgeS005G021082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((196321528099 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-78556378845 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082P07LogDown - (1 : Rat)) = N3.frac (-78556378845) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((196321528099 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (471199435043 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082P07LogDown + (1 : Rat)) = N3.frac (471199435043) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-78556378845 : Int) * 274877906944 * (471199435043 : Int) = (-78556378845 : Int) * 274877906944 * (471199435043 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082P07LogDown - (1 : Rat)) / (q11EdgeS005G021082P07LogDown + (1 : Rat))) = N3.frac (-78556378845) (471199435043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082P07LogDown = ((q11EdgeS005G021082P07LogDown - (1 : Rat)) / (q11EdgeS005G021082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082P07LogDown = N3.frac (-78556378845) (471199435043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-78556378845 : Int) * 471199435043 = (-78556378845 : Int) * 471199435043 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082P07LogDown = q11EdgeS005G021082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082P07LogH0 : Rat := ((5991191676688803507488011080880854660229722459042200027867002417417825675991067247974217679229554021720053653084816164 : Rat) / 5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739)
def q11EdgeS005G021082P07LogH1 : Rat := ((27186799480340434663153363113302202011459008084950392819382349343251192108459421672865255524171 : Rat) / 80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833)
def q11EdgeS005G021082P07LogH2 : Rat := ((122841663740625279229248308725079073155453263310110112647667832668917664 : Rat) / 601992743044008080667233898160725989298361914742136160759823962102617695)
def q11EdgeS005G021082P07LogH3 : Rat := ((554254282584689427209416940429465846419272379111 : Rat) / 3795856356855522694045960563156155112897205107677)
def q11EdgeS005G021082P07LogH4 : Rat := ((2497857925348418612336564 : Rat) / 21980861850899395264773051)
def q11EdgeS005G021082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P07LogP1 : Rat := ((6171104657239163534025 : Rat) / 222028907584842376411849)
def q11EdgeS005G021082P07LogP2 : Rat := ((38082532690598894046269710104857327332700625 : Rat) / 49296835803318476546051435885144871596067598801)
def q11EdgeS005G021082P07LogP3 : Rat := ((235011294846417528270890804899987406760392147047615533422326265625 : Rat) / 10945322600800146921222434512013199805424762086220657468360435674593049)
def q11EdgeS005G021082P07LogP4 : Rat := ((1450279296130533440290183889328762297535167036670579581330821966494625568148455875390625 : Rat) / 2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601)
def q11EdgeS005G021082P07LogP5 : Rat := ((8949825318648670915054853116111339318854275197428392524448568277488966103237161712029605814645821902353515625 : Rat) / 539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249)
def q11EdgeS005G021082P07LogP6 : Rat := ((55230308705389793882869893348699397049065297152083072301845425002216637789397759402761625952394530229264763403627380886758056640625 : Rat) / 119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401)
theorem q11EdgeS005G021082P07LogH6_exact : hsum (q11EdgeS005G021082P07LogY ^ 2) 6 0 = q11EdgeS005G021082P07LogH6 := by
  have hBridge1 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge8 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082P07LogH5_exact : hsum (q11EdgeS005G021082P07LogY ^ 2) 5 1 = q11EdgeS005G021082P07LogH5 := by
  have hBridge1 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge8 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6171104657239163534025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 222028907584842376411849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH6)) = q11EdgeS005G021082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 5 0 q11EdgeS005G021082P07LogH6 q11EdgeS005G021082P07LogH5 q11EdgeS005G021082P07LogH6_exact hBridge32
theorem q11EdgeS005G021082P07LogH4_exact : hsum (q11EdgeS005G021082P07LogY ^ 2) 4 2 = q11EdgeS005G021082P07LogH4 := by
  have hBridge1 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge8 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogH4 = N3.frac (2497857925348418612336564) (21980861850899395264773051) := by simp only [q11EdgeS005G021082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2442317983433266140530339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6171104657239163534025 : Int) * (1 : Int) * (2442317983433266140530339 : Int) = (6171104657239163534025 : Int) * 222028907584842376411849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH5) = N3.frac (6171104657239163534025) (2442317983433266140530339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2442317983433266140530339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21980861850899395264773051 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2442317983433266140530339 + (6171104657239163534025 : Int) * 9) * (21980861850899395264773051 : Int) = (2497857925348418612336564 : Int) * 9 * 2442317983433266140530339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH5)) = N3.frac (2497857925348418612336564) (21980861850899395264773051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21980861850899395264773051 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21980861850899395264773051 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2497857925348418612336564 : Int) * 21980861850899395264773051 = (2497857925348418612336564 : Int) * 21980861850899395264773051 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH5)) = q11EdgeS005G021082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 4 1 q11EdgeS005G021082P07LogH5 q11EdgeS005G021082P07LogH4 q11EdgeS005G021082P07LogH5_exact hBridge32
theorem q11EdgeS005G021082P07LogH3_exact : hsum (q11EdgeS005G021082P07LogY ^ 2) 3 3 = q11EdgeS005G021082P07LogH3 := by
  have hBridge1 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge8 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogH3 = N3.frac (554254282584689427209416940429465846419272379111) (3795856356855522694045960563156155112897205107677) := by simp only [q11EdgeS005G021082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P07LogH4 = N3.frac (2497857925348418612336564) (21980861850899395264773051) := by simp only [q11EdgeS005G021082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21980861850899395264773051 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (542265193836503242006565794736593587556743586811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6171104657239163534025 : Int) * (2497857925348418612336564 : Int) * (542265193836503242006565794736593587556743586811 : Int) = (1712726964026597886121592241838894123218398900 : Int) * 222028907584842376411849 * 21980861850899395264773051 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH4) = N3.frac (1712726964026597886121592241838894123218398900) (542265193836503242006565794736593587556743586811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (542265193836503242006565794736593587556743586811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3795856356855522694045960563156155112897205107677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 542265193836503242006565794736593587556743586811 + (1712726964026597886121592241838894123218398900 : Int) * 7) * (3795856356855522694045960563156155112897205107677 : Int) = (554254282584689427209416940429465846419272379111 : Int) * 7 * 542265193836503242006565794736593587556743586811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH4)) = N3.frac (554254282584689427209416940429465846419272379111) (3795856356855522694045960563156155112897205107677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3795856356855522694045960563156155112897205107677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3795856356855522694045960563156155112897205107677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (554254282584689427209416940429465846419272379111 : Int) * 3795856356855522694045960563156155112897205107677 = (554254282584689427209416940429465846419272379111 : Int) * 3795856356855522694045960563156155112897205107677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH4)) = q11EdgeS005G021082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 3 2 q11EdgeS005G021082P07LogH4 q11EdgeS005G021082P07LogH3 q11EdgeS005G021082P07LogH4_exact hBridge32
theorem q11EdgeS005G021082P07LogH2_exact : hsum (q11EdgeS005G021082P07LogY ^ 2) 2 4 = q11EdgeS005G021082P07LogH2 := by
  have hBridge1 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge8 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogH2 = N3.frac (122841663740625279229248308725079073155453263310110112647667832668917664) (601992743044008080667233898160725989298361914742136160759823962102617695) := by simp only [q11EdgeS005G021082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P07LogH3 = N3.frac (554254282584689427209416940429465846419272379111) (3795856356855522694045960563156155112897205107677) := by simp only [q11EdgeS005G021082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3795856356855522694045960563156155112897205107677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (120398548608801616133446779632145197859672382948427232151964792420523539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6171104657239163534025 : Int) * (554254282584689427209416940429465846419272379111 : Int) * (120398548608801616133446779632145197859672382948427232151964792420523539 : Int) = (488623026364732619160305818586775059156176072336576099140608049678825 : Int) * 222028907584842376411849 * 3795856356855522694045960563156155112897205107677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH3) = N3.frac (488623026364732619160305818586775059156176072336576099140608049678825) (120398548608801616133446779632145197859672382948427232151964792420523539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (120398548608801616133446779632145197859672382948427232151964792420523539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (601992743044008080667233898160725989298361914742136160759823962102617695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 120398548608801616133446779632145197859672382948427232151964792420523539 + (488623026364732619160305818586775059156176072336576099140608049678825 : Int) * 5) * (601992743044008080667233898160725989298361914742136160759823962102617695 : Int) = (122841663740625279229248308725079073155453263310110112647667832668917664 : Int) * 5 * 120398548608801616133446779632145197859672382948427232151964792420523539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH3)) = N3.frac (122841663740625279229248308725079073155453263310110112647667832668917664) (601992743044008080667233898160725989298361914742136160759823962102617695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (601992743044008080667233898160725989298361914742136160759823962102617695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (601992743044008080667233898160725989298361914742136160759823962102617695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (122841663740625279229248308725079073155453263310110112647667832668917664 : Int) * 601992743044008080667233898160725989298361914742136160759823962102617695 = (122841663740625279229248308725079073155453263310110112647667832668917664 : Int) * 601992743044008080667233898160725989298361914742136160759823962102617695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH3)) = q11EdgeS005G021082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 2 3 q11EdgeS005G021082P07LogH3 q11EdgeS005G021082P07LogH2 q11EdgeS005G021082P07LogH3_exact hBridge32
theorem q11EdgeS005G021082P07LogH1_exact : hsum (q11EdgeS005G021082P07LogY ^ 2) 1 5 = q11EdgeS005G021082P07LogH1 := by
  have hBridge1 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge8 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogH1 = N3.frac (27186799480340434663153363113302202011459008084950392819382349343251192108459421672865255524171) (80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833) := by simp only [q11EdgeS005G021082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P07LogH2 = N3.frac (122841663740625279229248308725079073155453263310110112647667832668917664) (601992743044008080667233898160725989298361914742136160759823962102617695) := by simp only [q11EdgeS005G021082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (601992743044008080667233898160725989298361914742136160759823962102617695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26731958222412766694851808162506344818637924802085014342184279923396215134062198506288863013611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6171104657239163534025 : Int) * (122841663740625279229248308725079073155453263310110112647667832668917664 : Int) * (26731958222412766694851808162506344818637924802085014342184279923396215134062198506288863013611 : Int) = (151613752642555989433851650265285730940361094288459492399356473284992324799074388858797503520 : Int) * 222028907584842376411849 * 601992743044008080667233898160725989298361914742136160759823962102617695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH2) = N3.frac (151613752642555989433851650265285730940361094288459492399356473284992324799074388858797503520) (26731958222412766694851808162506344818637924802085014342184279923396215134062198506288863013611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26731958222412766694851808162506344818637924802085014342184279923396215134062198506288863013611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26731958222412766694851808162506344818637924802085014342184279923396215134062198506288863013611 + (151613752642555989433851650265285730940361094288459492399356473284992324799074388858797503520 : Int) * 3) * (80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833 : Int) = (27186799480340434663153363113302202011459008084950392819382349343251192108459421672865255524171 : Int) * 3 * 26731958222412766694851808162506344818637924802085014342184279923396215134062198506288863013611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH2)) = N3.frac (27186799480340434663153363113302202011459008084950392819382349343251192108459421672865255524171) (80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27186799480340434663153363113302202011459008084950392819382349343251192108459421672865255524171 : Int) * 80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833 = (27186799480340434663153363113302202011459008084950392819382349343251192108459421672865255524171 : Int) * 80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH2)) = q11EdgeS005G021082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 1 4 q11EdgeS005G021082P07LogH2 q11EdgeS005G021082P07LogH1 q11EdgeS005G021082P07LogH2_exact hBridge32
theorem q11EdgeS005G021082P07LogH0_exact : hsum (q11EdgeS005G021082P07LogY ^ 2) 0 6 = q11EdgeS005G021082P07LogH0 := by
  have hBridge1 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge8 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082P07LogH0 = N3.frac (5991191676688803507488011080880854660229722459042200027867002417417825675991067247974217679229554021720053653084816164) (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739) := by simp only [q11EdgeS005G021082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082P07LogH1 = N3.frac (27186799480340434663153363113302202011459008084950392819382349343251192108459421672865255524171) (80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833) := by simp only [q11EdgeS005G021082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6171104657239163534025 : Int) * (27186799480340434663153363113302202011459008084950392819382349343251192108459421672865255524171 : Int) * (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 : Int) = (55924194962852042445912399092618535418003627759504340220562519753077929775984893022966285094765588707714130056139425 : Int) * 222028907584842376411849 * 80195874667238300084555424487519034455913774406255043026552839770188645402186595518866589040833 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH1) = N3.frac (55924194962852042445912399092618535418003627759504340220562519753077929775984893022966285094765588707714130056139425) (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 + (55924194962852042445912399092618535418003627759504340220562519753077929775984893022966285094765588707714130056139425 : Int) * 1) * (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 : Int) = (5991191676688803507488011080880854660229722459042200027867002417417825675991067247974217679229554021720053653084816164 : Int) * 1 * 5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH1)) = N3.frac (5991191676688803507488011080880854660229722459042200027867002417417825675991067247974217679229554021720053653084816164) (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5991191676688803507488011080880854660229722459042200027867002417417825675991067247974217679229554021720053653084816164 : Int) * 5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 = (5991191676688803507488011080880854660229722459042200027867002417417825675991067247974217679229554021720053653084816164 : Int) * 5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082P07LogY ^ 2) * q11EdgeS005G021082P07LogH1)) = q11EdgeS005G021082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 0 5 q11EdgeS005G021082P07LogH1 q11EdgeS005G021082P07LogH0 q11EdgeS005G021082P07LogH1_exact hBridge32
theorem q11EdgeS005G021082P07LogP0_exact : (q11EdgeS005G021082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P07LogP0 := by
  have hBridge1 : q11EdgeS005G021082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082P07LogP1_exact : (q11EdgeS005G021082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P07LogP1 := by
  have hBridge1 : q11EdgeS005G021082P07LogP1 = N3.frac (6171104657239163534025) (222028907584842376411849) := by simp only [q11EdgeS005G021082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge10 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6171104657239163534025 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 1 * 222028907584842376411849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P07LogP0 * (q11EdgeS005G021082P07LogY ^ 2)) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6171104657239163534025 : Int) * 222028907584842376411849 = (6171104657239163534025 : Int) * 222028907584842376411849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P07LogP0 * (q11EdgeS005G021082P07LogY ^ 2)) = q11EdgeS005G021082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 0 q11EdgeS005G021082P07LogP0 q11EdgeS005G021082P07LogP1 q11EdgeS005G021082P07LogP0_exact hBridge19
theorem q11EdgeS005G021082P07LogP2_exact : (q11EdgeS005G021082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P07LogP2 := by
  have hBridge1 : q11EdgeS005G021082P07LogP2 = N3.frac (38082532690598894046269710104857327332700625) (49296835803318476546051435885144871596067598801) := by simp only [q11EdgeS005G021082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P07LogP1 = N3.frac (6171104657239163534025) (222028907584842376411849) := by simp only [q11EdgeS005G021082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge10 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge9.trans hBridge8
  have hInt11 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (49296835803318476546051435885144871596067598801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6171104657239163534025 : Int) * (6171104657239163534025 : Int) * (49296835803318476546051435885144871596067598801 : Int) = (38082532690598894046269710104857327332700625 : Int) * 222028907584842376411849 * 222028907584842376411849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P07LogP1 * (q11EdgeS005G021082P07LogY ^ 2)) = N3.frac (38082532690598894046269710104857327332700625) (49296835803318476546051435885144871596067598801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49296835803318476546051435885144871596067598801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (49296835803318476546051435885144871596067598801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38082532690598894046269710104857327332700625 : Int) * 49296835803318476546051435885144871596067598801 = (38082532690598894046269710104857327332700625 : Int) * 49296835803318476546051435885144871596067598801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P07LogP1 * (q11EdgeS005G021082P07LogY ^ 2)) = q11EdgeS005G021082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 1 q11EdgeS005G021082P07LogP1 q11EdgeS005G021082P07LogP2 q11EdgeS005G021082P07LogP1_exact hBridge19
theorem q11EdgeS005G021082P07LogP3_exact : (q11EdgeS005G021082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P07LogP3 := by
  have hBridge1 : q11EdgeS005G021082P07LogP3 = N3.frac (235011294846417528270890804899987406760392147047615533422326265625) (10945322600800146921222434512013199805424762086220657468360435674593049) := by simp only [q11EdgeS005G021082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P07LogP2 = N3.frac (38082532690598894046269710104857327332700625) (49296835803318476546051435885144871596067598801) := by simp only [q11EdgeS005G021082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge10 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge9.trans hBridge8
  have hInt11 : (49296835803318476546051435885144871596067598801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10945322600800146921222434512013199805424762086220657468360435674593049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38082532690598894046269710104857327332700625 : Int) * (6171104657239163534025 : Int) * (10945322600800146921222434512013199805424762086220657468360435674593049 : Int) = (235011294846417528270890804899987406760392147047615533422326265625 : Int) * 49296835803318476546051435885144871596067598801 * 222028907584842376411849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P07LogP2 * (q11EdgeS005G021082P07LogY ^ 2)) = N3.frac (235011294846417528270890804899987406760392147047615533422326265625) (10945322600800146921222434512013199805424762086220657468360435674593049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10945322600800146921222434512013199805424762086220657468360435674593049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10945322600800146921222434512013199805424762086220657468360435674593049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (235011294846417528270890804899987406760392147047615533422326265625 : Int) * 10945322600800146921222434512013199805424762086220657468360435674593049 = (235011294846417528270890804899987406760392147047615533422326265625 : Int) * 10945322600800146921222434512013199805424762086220657468360435674593049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P07LogP2 * (q11EdgeS005G021082P07LogY ^ 2)) = q11EdgeS005G021082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 2 q11EdgeS005G021082P07LogP2 q11EdgeS005G021082P07LogP3 q11EdgeS005G021082P07LogP2_exact hBridge19
theorem q11EdgeS005G021082P07LogP4_exact : (q11EdgeS005G021082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P07LogP4 := by
  have hBridge1 : q11EdgeS005G021082P07LogP4 = N3.frac (1450279296130533440290183889328762297535167036670579581330821966494625568148455875390625) (2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601) := by simp only [q11EdgeS005G021082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P07LogP3 = N3.frac (235011294846417528270890804899987406760392147047615533422326265625) (10945322600800146921222434512013199805424762086220657468360435674593049) := by simp only [q11EdgeS005G021082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge10 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge9.trans hBridge8
  have hInt11 : (10945322600800146921222434512013199805424762086220657468360435674593049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235011294846417528270890804899987406760392147047615533422326265625 : Int) * (6171104657239163534025 : Int) * (2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601 : Int) = (1450279296130533440290183889328762297535167036670579581330821966494625568148455875390625 : Int) * 10945322600800146921222434512013199805424762086220657468360435674593049 * 222028907584842376411849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P07LogP3 * (q11EdgeS005G021082P07LogY ^ 2)) = N3.frac (1450279296130533440290183889328762297535167036670579581330821966494625568148455875390625) (2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1450279296130533440290183889328762297535167036670579581330821966494625568148455875390625 : Int) * 2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601 = (1450279296130533440290183889328762297535167036670579581330821966494625568148455875390625 : Int) * 2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P07LogP3 * (q11EdgeS005G021082P07LogY ^ 2)) = q11EdgeS005G021082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 3 q11EdgeS005G021082P07LogP3 q11EdgeS005G021082P07LogP4 q11EdgeS005G021082P07LogP3_exact hBridge19
theorem q11EdgeS005G021082P07LogP5_exact : (q11EdgeS005G021082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P07LogP5 := by
  have hBridge1 : q11EdgeS005G021082P07LogP5 = N3.frac (8949825318648670915054853116111339318854275197428392524448568277488966103237161712029605814645821902353515625) (539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249) := by simp only [q11EdgeS005G021082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P07LogP4 = N3.frac (1450279296130533440290183889328762297535167036670579581330821966494625568148455875390625) (2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601) := by simp only [q11EdgeS005G021082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge10 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge9.trans hBridge8
  have hInt11 : (2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1450279296130533440290183889328762297535167036670579581330821966494625568148455875390625 : Int) * (6171104657239163534025 : Int) * (539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249 : Int) = (8949825318648670915054853116111339318854275197428392524448568277488966103237161712029605814645821902353515625 : Int) * 2430178020219342426804709832955122256239811345644092212925843629399655921278381682389896637601 * 222028907584842376411849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P07LogP4 * (q11EdgeS005G021082P07LogY ^ 2)) = N3.frac (8949825318648670915054853116111339318854275197428392524448568277488966103237161712029605814645821902353515625) (539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8949825318648670915054853116111339318854275197428392524448568277488966103237161712029605814645821902353515625 : Int) * 539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249 = (8949825318648670915054853116111339318854275197428392524448568277488966103237161712029605814645821902353515625 : Int) * 539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P07LogP4 * (q11EdgeS005G021082P07LogY ^ 2)) = q11EdgeS005G021082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 4 q11EdgeS005G021082P07LogP4 q11EdgeS005G021082P07LogP5 q11EdgeS005G021082P07LogP4_exact hBridge19
theorem q11EdgeS005G021082P07LogP6_exact : (q11EdgeS005G021082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P07LogP6 := by
  have hBridge1 : q11EdgeS005G021082P07LogP6 = N3.frac (55230308705389793882869893348699397049065297152083072301845425002216637789397759402761625952394530229264763403627380886758056640625) (119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401) := by simp only [q11EdgeS005G021082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082P07LogP5 = N3.frac (8949825318648670915054853116111339318854275197428392524448568277488966103237161712029605814645821902353515625) (539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249) := by simp only [q11EdgeS005G021082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge10 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge9.trans hBridge8
  have hInt11 : (539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8949825318648670915054853116111339318854275197428392524448568277488966103237161712029605814645821902353515625 : Int) * (6171104657239163534025 : Int) * (119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401 : Int) = (55230308705389793882869893348699397049065297152083072301845425002216637789397759402761625952394530229264763403627380886758056640625 : Int) * 539569771065995587731099880162566920437428984662063244331494536151340704201371123177386490375889857546576320275334249 * 222028907584842376411849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082P07LogP5 * (q11EdgeS005G021082P07LogY ^ 2)) = N3.frac (55230308705389793882869893348699397049065297152083072301845425002216637789397759402761625952394530229264763403627380886758056640625) (119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55230308705389793882869893348699397049065297152083072301845425002216637789397759402761625952394530229264763403627380886758056640625 : Int) * 119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401 = (55230308705389793882869893348699397049065297152083072301845425002216637789397759402761625952394530229264763403627380886758056640625 : Int) * 119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082P07LogP5 * (q11EdgeS005G021082P07LogY ^ 2)) = q11EdgeS005G021082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07LogY ^ 2) 5 q11EdgeS005G021082P07LogP5 q11EdgeS005G021082P07LogP6 q11EdgeS005G021082P07LogP5_exact hBridge19
def q11EdgeS005G021082P07LogPositive : QI := ⟨((98014293001 : Rat) / 274877906944), ((196028586177 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082P07LogPositive_exact : logPos q11EdgeS005G021082P07LogArgument q11EdgeS005G021082P07LogK = q11EdgeS005G021082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082P07LogArgument q11EdgeS005G021082P07LogK q11EdgeS005G021082P07LogDown q11EdgeS005G021082P07LogUp q11EdgeS005G021082P07LogY q11EdgeS005G021082P07LogH0 q11EdgeS005G021082P07LogP6 q11EdgeS005G021082P07LogPositive
    q11EdgeS005G021082P07LogDown_exact q11EdgeS005G021082P07LogUp_exact q11EdgeS005G021082P07LogY_exact q11EdgeS005G021082P07LogH0_exact q11EdgeS005G021082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P07LogDown = N3.frac (196321528099) (274877906944) := by simp only [q11EdgeS005G021082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P07LogUp = N3.frac (785286112397) (1099511627776) := by simp only [q11EdgeS005G021082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P07LogY = N3.frac (-78556378845) (471199435043) := by simp only [q11EdgeS005G021082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082P07LogH0 = N3.frac (5991191676688803507488011080880854660229722459042200027867002417417825675991067247974217679229554021720053653084816164) (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739) := by simp only [q11EdgeS005G021082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P07LogP6 = N3.frac (55230308705389793882869893348699397049065297152083072301845425002216637789397759402761625952394530229264763403627380886758056640625) (119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401) := by simp only [q11EdgeS005G021082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (196321528099 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (471199435043 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-78556378845 : Int) * 1 < (0 : Int) * 471199435043 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G021082P07LogY) = N3.frac (78556378845) (471199435043) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-78556378845) (471199435043))
  have hInt18 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-78556378845 : Int) * (5991191676688803507488011080880854660229722459042200027867002417417825675991067247974217679229554021720053653084816164 : Int) * (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 : Int) = (-470646323086976403503992992765234354996389832221724061231389799177205540459322499567734202802053533450633893305457021496363650580 : Int) * 471199435043 * 5935267481725951465042098681788236124811718831282695687646439897664747746215082354951251394134788433012339523028676739 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0) = N3.frac (-470646323086976403503992992765234354996389832221724061231389799177205540459322499567734202802053533450633893305457021496363650580) (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-470646323086976403503992992765234354996389832221724061231389799177205540459322499567734202802053533450633893305457021496363650580 : Int) * (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 : Int) = (-941292646173952807007985985530468709992779664443448122462779598354411080918644999135468405604107066901267786610914042992727301160 : Int) * 1 * 2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) = N3.frac (-941292646173952807007985985530468709992779664443448122462779598354411080918644999135468405604107066901267786610914042992727301160) (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56449733235030696828061889350449694530585243369235713858167886071664905167133300102285757310349265024855052606608595407920355607972762686265956075440243 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (78556378845 : Int) * (55230308705389793882869893348699397049065297152083072301845425002216637789397759402761625952394530229264763403627380886758056640625 : Int) * (56449733235030696828061889350449694530585243369235713858167886071664905167133300102285757310349265024855052606608595407920355607972762686265956075440243 : Int) = (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125 : Int) * 471199435043 * 119800086835586492360992899278257835478134977907339616840058992319340044406890424630474077396206724434672048059475490120999210308411759116401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) = N3.frac (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125) (56449733235030696828061889350449694530585243369235713858167886071664905167133300102285757310349265024855052606608595407920355607972762686265956075440243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (471199435043 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-78556378845 : Int) * (-78556378845 : Int) * (222028907584842376411849 : Int) = (6171104657239163534025 : Int) * 471199435043 * 471199435043 := by decide +kernel
  have hBridge37 : (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) = N3.frac (6171104657239163534025) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G021082P07LogY ^ 2) = (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogY) := pow_two q11EdgeS005G021082P07LogY
  have hBridge39 : (q11EdgeS005G021082P07LogY ^ 2) = N3.frac (6171104657239163534025) (222028907584842376411849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 222028907584842376411849 - (6171104657239163534025 : Int) * 1) * (222028907584842376411849 : Int) = (215857802927603212877824 : Int) * 1 * 222028907584842376411849 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2)) = N3.frac (215857802927603212877824) (222028907584842376411849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (56449733235030696828061889350449694530585243369235713858167886071664905167133300102285757310349265024855052606608595407920355607972762686265956075440243 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (222028907584842376411849 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (54880760908607431489377604763047391389120571272305689927373959537390037774678335251094212601574666401073933689158632031227223332389782262895307881709568 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (215857802927603212877824 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125 : Int) * 222028907584842376411849 * (54880760908607431489377604763047391389120571272305689927373959537390037774678335251094212601574666401073933689158632031227223332389782262895307881709568 : Int) = (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125 : Int) * 56449733235030696828061889350449694530585243369235713858167886071664905167133300102285757310349265024855052606608595407920355607972762686265956075440243 * (215857802927603212877824 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))) = N3.frac (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125) (54880760908607431489377604763047391389120571272305689927373959537390037774678335251094212601574666401073933689158632031227223332389782262895307881709568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (54880760908607431489377604763047391389120571272305689927373959537390037774678335251094212601574666401073933689158632031227223332389782262895307881709568 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125 : Int) * (27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784 : Int) = (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125 : Int) * 1 * 54880760908607431489377604763047391389120571272305689927373959537390037774678335251094212601574666401073933689158632031227223332389782262895307881709568 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2)))) = N3.frac (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125) (27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G021082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G021082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G021082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G021082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((785286112397 : Int) * 274877906944 - (196321528099 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G021082P07LogUp - q11EdgeS005G021082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (785286112396 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (196321528099 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (785286112396 : Int) = (1 : Int) * 1099511627776 * (196321528099 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P07LogUp - q11EdgeS005G021082P07LogDown) / q11EdgeS005G021082P07LogDown) = N3.frac (1) (785286112396) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-941292646173952807007985985530468709992779664443448122462779598354411080918644999135468405604107066901267786610914042992727301160 : Int) * 27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784 - (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125 : Int) * 2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777) * (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) = (-101592681305235246309106654375970419103618652375782605619721370406945801123111577545438648260549224261967649548440953136839371613552355550563548860097295 : Int) * 2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 * 27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) = N3.frac (-101592681305235246309106654375970419103618652375782605619721370406945801123111577545438648260549224261967649548440953136839371613552355550563548860097295) (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G021082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-101592681305235246309106654375970419103618652375782605619721370406945801123111577545438648260549224261967649548440953136839371613552355550563548860097295 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624) * (143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 : Int) = (51321871039431630614486049183436774574156741717117671384169743689529488510909456006367222501527645754321834184144805328801696803110836511752166663966098959807255691429 : Int) * 301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) + ((q11EdgeS005G021082P07LogK : Rat) * L2.lo)) = N3.frac (51321871039431630614486049183436774574156741717117671384169743689529488510909456006367222501527645754321834184144805328801696803110836511752166663966098959807255691429) (143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-941292646173952807007985985530468709992779664443448122462779598354411080918644999135468405604107066901267786610914042992727301160 : Int) * 27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784 + (4338693054386902141659190897745175522609448536221537408655295399104165162946073712037503227544488651595927459744644180155277941316905517578125 : Int) * 2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777) * (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) = (-101592681209783999112594807259468219353224790878374737822847547416529302342819943960625026595724153255988899213330549022457199650136240841591627473378545 : Int) * 2796694684218357656879475063069671894974765548046170443041094874109883873033654347218747650722178433427745633898812567704675564777 * 27440380454303715744688802381523695694560285636152844963686979768695018887339167625547106300787333200536966844579316015613611666194891131447653940854784 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) = N3.frac (-101592681209783999112594807259468219353224790878374737822847547416529302342819943960625026595724153255988899213330549022457199650136240841591627473378545) (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (785286112396 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-101592681209783999112594807259468219353224790878374737822847547416529302342819943960625026595724153255988899213330549022457199650136240841591627473378545 : Int) * 785286112396 + (1 : Int) * 301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624) * (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) = (-101592681209399624322015130668776106239319773977306994950075521216500395678233217933583831020406625265015184424420191240805929603687429086807386048322801 : Int) * 301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 * 785286112396 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) + ((q11EdgeS005G021082P07LogUp - q11EdgeS005G021082P07LogDown) / q11EdgeS005G021082P07LogDown)) = N3.frac (-101592681209399624322015130668776106239319773977306994950075521216500395678233217933583831020406625265015184424420191240805929603687429086807386048322801) (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G021082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-101592681209399624322015130668776106239319773977306994950075521216500395678233217933583831020406625265015184424420191240805929603687429086807386048322801 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624) * (143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 : Int) = (51321871085129616257583625273387170986763198104004445124120883298123947443537570892322299886430280299091828582895788834641687726589582420454975301634059032537283936091 : Int) * 301844184997340873191576826196760652640163141997681294600556777455645207760730843881018169308660665205906635290372476171749728328143802445924193349402624 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) + ((q11EdgeS005G021082P07LogUp - q11EdgeS005G021082P07LogDown) / q11EdgeS005G021082P07LogDown)) + ((q11EdgeS005G021082P07LogK : Rat) * L2.hi)) = N3.frac (51321871085129616257583625273387170986763198104004445124120883298123947443537570892322299886430280299091828582895788834641687726589582420454975301634059032537283936091) (143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (392057172004 : Int) * 143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 ≤ (51321871039431630614486049183436774574156741717117671384169743689529488510909456006367222501527645754321834184144805328801696803110836511752166663966098959807255691429 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (51321871039431630614486049183436774574156741717117671384169743689529488510909456006367222501527645754321834184144805328801696803110836511752166663966098959807255691429 : Int) * 1099511627776 < ((392057172004 : Int)+1) * 143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) + ((q11EdgeS005G021082P07LogK : Rat) * L2.lo))) = N3.frac (392057172004) 1099511627776 := root129_rdn_cert (392057172004 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((392057172354 : Int)-1) * 143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 < (51321871085129616257583625273387170986763198104004445124120883298123947443537570892322299886430280299091828582895788834641687726589582420454975301634059032537283936091 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (51321871085129616257583625273387170986763198104004445124120883298123947443537570892322299886430280299091828582895788834641687726589582420454975301634059032537283936091 : Int) * 1099511627776 ≤ (392057172354 : Int) * 143930523394270359607494748209362341232377596854057929325369251945326427345624372425564846662836392023995702405153501592516769565650845740282150912000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) + ((q11EdgeS005G021082P07LogUp - q11EdgeS005G021082P07LogDown) / q11EdgeS005G021082P07LogDown)) + ((q11EdgeS005G021082P07LogK : Rat) * L2.hi))) = N3.frac (392057172354) 1099511627776 := root129_rup_cert (392057172354 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G021082P07LogPositive.lo = N3.frac (98014293001) (274877906944) := by simp only [q11EdgeS005G021082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G021082P07LogPositive.hi = N3.frac (196028586177) (549755813888) := by simp only [q11EdgeS005G021082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (392057172004 : Int) * 274877906944 = (98014293001 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) + ((q11EdgeS005G021082P07LogK : Rat) * L2.lo))) = q11EdgeS005G021082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (392057172354 : Int) * 549755813888 = (196028586177 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G021082P07LogY * q11EdgeS005G021082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G021082P07LogY) * q11EdgeS005G021082P07LogP6) / ((1 : Rat) - (q11EdgeS005G021082P07LogY ^ 2))))) + ((q11EdgeS005G021082P07LogUp - q11EdgeS005G021082P07LogDown) / q11EdgeS005G021082P07LogDown)) + ((q11EdgeS005G021082P07LogK : Rat) * L2.hi))) = q11EdgeS005G021082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G021082P07LogValue : QI := ⟨((98014293001 : Rat) / 274877906944), ((196028586177 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082P07LogValue_exact : logI q11EdgeS005G021082P07LogArgument = q11EdgeS005G021082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082P07LogArgument q11EdgeS005G021082P07LogK q11EdgeS005G021082P07LogPositive q11EdgeS005G021082P07LogValue q11EdgeS005G021082P07LogK_exact q11EdgeS005G021082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P07LogArgument = N3.frac (15075762816895784883937554748565741465678489) (10554100125478968452657781998268570281640625) := by simp only [q11EdgeS005G021082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10554100125478968452657781998268570281640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10554100125478968452657781998268570281640625 < (15075762816895784883937554748565741465678489 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P07LogPositive.lo = N3.frac (98014293001) (274877906944) := by simp only [q11EdgeS005G021082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082P07LogPositive.hi = N3.frac (196028586177) (549755813888) := by simp only [q11EdgeS005G021082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082P07LogValue.lo = N3.frac (98014293001) (274877906944) := by simp only [q11EdgeS005G021082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082P07LogValue.hi = N3.frac (196028586177) (549755813888) := by simp only [q11EdgeS005G021082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (98014293001 : Int) * 274877906944 = (98014293001 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082P07LogPositive.lo = q11EdgeS005G021082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (196028586177 : Int) * 549755813888 = (196028586177 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082P07LogPositive.hi = q11EdgeS005G021082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082P07AtanMagnitude : Rat := ((2544876746087345188933 : Rat) / 2932467419106250000000)
def q11EdgeS005G021082P07AtanReduced : Rat := ((2544876746087345188933 : Rat) / 2932467419106250000000)
def q11EdgeS005G021082P07AtanRatio : Rat := ((1382104727030630755732 : Rat) / 19364499914687035566799)
def q11EdgeS005G021082P07AtanDown : Rat := ((78475572561 : Rat) / 1099511627776)
def q11EdgeS005G021082P07AtanUp : Rat := ((39237786281 : Rat) / 549755813888)
def q11EdgeS005G021082P07AtanIndex : Nat := 3
theorem q11EdgeS005G021082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082P07AtanArgument = q11EdgeS005G021082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082P07AtanArgument = N3.frac (-2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2932467419106250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2544876746087345188933 : Int) * 1 < (0 : Int) * 2932467419106250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G021082P07AtanArgument) = N3.frac (2544876746087345188933) (2932467419106250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2544876746087345188933) (2932467419106250000000))
  have hBridge8 : q11EdgeS005G021082P07AtanMagnitude = N3.frac (2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2544876746087345188933 : Int) * 2932467419106250000000 = (2544876746087345188933 : Int) * 2932467419106250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G021082P07AtanArgument) = q11EdgeS005G021082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G021082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082P07AtanMagnitude = q11EdgeS005G021082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G021082P07AtanMagnitude = N3.frac (2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2932467419106250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (2544876746087345188933 : Int) * 1 ≤ (1 : Int) * 2932467419106250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G021082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082P07AtanReduced = N3.frac (2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2544876746087345188933 : Int) * 2932467419106250000000 = (2544876746087345188933 : Int) * 2932467419106250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082P07AtanMagnitude = q11EdgeS005G021082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082P07AtanIndex_exact : atIdx q11EdgeS005G021082P07AtanReduced = q11EdgeS005G021082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G021082P07AtanReduced = N3.frac (2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2932467419106250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2932467419106250000000 ≤ (2544876746087345188933 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2932467419106250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2932467419106250000000 ≤ (2544876746087345188933 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2932467419106250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2932467419106250000000 ≤ (2544876746087345188933 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G021082P07AtanIndex]
theorem q11EdgeS005G021082P07AtanRatio_exact : (q11EdgeS005G021082P07AtanReduced - (q11EdgeS005G021082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082P07AtanReduced * ((q11EdgeS005G021082P07AtanIndex : Rat) / 4)) = q11EdgeS005G021082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G021082P07AtanReduced = N3.frac (2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G021082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G021082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G021082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((2544876746087345188933 : Int) * 4 - (3 : Int) * 2932467419106250000000) * (2932467419106250000000 : Int) = (345526181757657688933 : Int) * 2932467419106250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082P07AtanReduced - ((q11EdgeS005G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (345526181757657688933) (2932467419106250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2544876746087345188933 : Int) * (3 : Int) * (11729869676425000000000 : Int) = (7634630238262035566799 : Int) * 2932467419106250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082P07AtanReduced * ((q11EdgeS005G021082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (7634630238262035566799) (11729869676425000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 11729869676425000000000 + (7634630238262035566799 : Int) * 1) * (11729869676425000000000 : Int) = (19364499914687035566799 : Int) * 1 * 11729869676425000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082P07AtanReduced * ((q11EdgeS005G021082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19364499914687035566799) (11729869676425000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2932467419106250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (11729869676425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19364499914687035566799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19364499914687035566799 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (345526181757657688933 : Int) * 11729869676425000000000 * (19364499914687035566799 : Int) = (1382104727030630755732 : Int) * 2932467419106250000000 * (19364499914687035566799 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082P07AtanReduced - ((q11EdgeS005G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P07AtanReduced * ((q11EdgeS005G021082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1382104727030630755732) (19364499914687035566799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082P07AtanRatio = N3.frac (1382104727030630755732) (19364499914687035566799) := by simp only [q11EdgeS005G021082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (19364499914687035566799 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (19364499914687035566799 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1382104727030630755732 : Int) * 19364499914687035566799 = (1382104727030630755732 : Int) * 19364499914687035566799 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082P07AtanReduced - ((q11EdgeS005G021082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082P07AtanReduced * ((q11EdgeS005G021082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082P07AtanDown_exact : rdn q11EdgeS005G021082P07AtanRatio = q11EdgeS005G021082P07AtanDown := by
  have hBridge1 : q11EdgeS005G021082P07AtanRatio = N3.frac (1382104727030630755732) (19364499914687035566799) := by simp only [q11EdgeS005G021082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19364499914687035566799 : Nat) := by decide +kernel
  have hInt3 : (78475572561 : Int) * 19364499914687035566799 ≤ (1382104727030630755732 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1382104727030630755732 : Int) * 1099511627776 < ((78475572561 : Int)+1) * 19364499914687035566799 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082P07AtanRatio) = N3.frac (78475572561) 1099511627776 := root129_rdn_cert (78475572561 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (78475572561 : Int) * 1099511627776 = (78475572561 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082P07AtanRatio) = q11EdgeS005G021082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082P07AtanUp_exact : rup q11EdgeS005G021082P07AtanRatio = q11EdgeS005G021082P07AtanUp := by
  have hBridge1 : q11EdgeS005G021082P07AtanRatio = N3.frac (1382104727030630755732) (19364499914687035566799) := by simp only [q11EdgeS005G021082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (19364499914687035566799 : Nat) := by decide +kernel
  have hInt3 : ((78475572562 : Int)-1) * 19364499914687035566799 < (1382104727030630755732 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1382104727030630755732 : Int) * 1099511627776 ≤ (78475572562 : Int) * 19364499914687035566799 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082P07AtanRatio) = N3.frac (78475572562) 1099511627776 := root129_rup_cert (78475572562 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082P07AtanUp = N3.frac (39237786281) (549755813888) := by simp only [q11EdgeS005G021082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (78475572562 : Int) * 549755813888 = (39237786281 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082P07AtanRatio) = q11EdgeS005G021082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082P07AtanH0 : Rat := ((992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G021082P07AtanH1 : Rat := ((819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G021082P07AtanH2 : Rat := ((135554147778930742813767155450311983800498806566400079553174537153247158077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G021082P07AtanH3 : Rat := ((16013086804664052204452814457481184901287387393735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G021082P07AtanH4 : Rat := ((13242758276361929936879447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G021082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082P07AtanP1 : Rat := ((6158415488776776098721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G021082P07AtanP2 : Rat := ((37926081332405698058746627889240216737835841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G021082P07AtanP3 : Rat := ((233564566706095000721598210792573587993583389266338017804508059361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G021082P07AtanP4 : Rat := ((1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G021082P07AtanP5 : Rat := ((8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G021082P07AtanP6 : Rat := ((54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G021082P07AtanH6_exact : hsum (-q11EdgeS005G021082P07AtanDown ^ 2) 6 0 = q11EdgeS005G021082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge8 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (-6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082P07AtanH5_exact : hsum (-q11EdgeS005G021082P07AtanDown ^ 2) 5 1 = q11EdgeS005G021082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge8 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (-6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6158415488776776098721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH6)) = q11EdgeS005G021082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P07AtanDown ^ 2) 5 0 q11EdgeS005G021082P07AtanH6 q11EdgeS005G021082P07AtanH5 q11EdgeS005G021082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e5551cfd859e620 : q11EdgeS005G021082P07AtanH4 = N3.frac (13242758276361929936879447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanH4_exact : hsum (-q11EdgeS005G021082P07AtanDown ^ 2) 4 2 = q11EdgeS005G021082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge8 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (-6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P07AtanH4 = N3.frac (13242758276361929936879447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e5551cfd859e620
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6158415488776776098721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6158415488776776098721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH5) = N3.frac (-6158415488776776098721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6158415488776776098721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13242758276361929936879447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH5)) = N3.frac (13242758276361929936879447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13242758276361929936879447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13242758276361929936879447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH5)) = q11EdgeS005G021082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P07AtanDown ^ 2) 4 1 q11EdgeS005G021082P07AtanH5 q11EdgeS005G021082P07AtanH4 q11EdgeS005G021082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d4856e0461b12a30 : q11EdgeS005G021082P07AtanH3 = N3.frac (16013086804664052204452814457481184901287387393735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanH3_exact : hsum (-q11EdgeS005G021082P07AtanDown ^ 2) 3 3 = q11EdgeS005G021082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge8 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (-6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P07AtanH3 = N3.frac (16013086804664052204452814457481184901287387393735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4856e0461b12a30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P07AtanH4 = N3.frac (13242758276361929936879447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e5551cfd859e620
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6158415488776776098721 : Int) * (13242758276361929936879447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9061600853697127969674100342561187846838654143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH4) = N3.frac (-9061600853697127969674100342561187846838654143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9061600853697127969674100342561187846838654143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16013086804664052204452814457481184901287387393735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH4)) = N3.frac (16013086804664052204452814457481184901287387393735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16013086804664052204452814457481184901287387393735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16013086804664052204452814457481184901287387393735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH4)) = q11EdgeS005G021082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P07AtanDown ^ 2) 3 2 q11EdgeS005G021082P07AtanH4 q11EdgeS005G021082P07AtanH3 q11EdgeS005G021082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13cf2c5f5d9ce515 : q11EdgeS005G021082P07AtanH2 = N3.frac (135554147778930742813767155450311983800498806566400079553174537153247158077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanH2_exact : hsum (-q11EdgeS005G021082P07AtanDown ^ 2) 2 4 = q11EdgeS005G021082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge8 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (-6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P07AtanH2 = N3.frac (135554147778930742813767155450311983800498806566400079553174537153247158077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13cf2c5f5d9ce515
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P07AtanH3 = N3.frac (16013086804664052204452814457481184901287387393735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4856e0461b12a30
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6158415488776776098721 : Int) * (16013086804664052204452814457481184901287387393735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-98615241800970112829350421378548383643490698604516044437828069256912935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH3) = N3.frac (-98615241800970112829350421378548383643490698604516044437828069256912935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-98615241800970112829350421378548383643490698604516044437828069256912935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135554147778930742813767155450311983800498806566400079553174537153247158077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH3)) = N3.frac (135554147778930742813767155450311983800498806566400079553174537153247158077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135554147778930742813767155450311983800498806566400079553174537153247158077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135554147778930742813767155450311983800498806566400079553174537153247158077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH3)) = q11EdgeS005G021082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P07AtanDown ^ 2) 2 3 q11EdgeS005G021082P07AtanH3 q11EdgeS005G021082P07AtanH2 q11EdgeS005G021082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_40fd5acd6918e040 : q11EdgeS005G021082P07AtanH1 = N3.frac (819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanH1_exact : hsum (-q11EdgeS005G021082P07AtanDown ^ 2) 1 5 = q11EdgeS005G021082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge8 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (-6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P07AtanH1 = N3.frac (819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40fd5acd6918e040
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P07AtanH2 = N3.frac (135554147778930742813767155450311983800498806566400079553174537153247158077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13cf2c5f5d9ce515
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6158415488776776098721 : Int) * (135554147778930742813767155450311983800498806566400079553174537153247158077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-834798763249703108700816079314633592728975847222899964063166860408367685634075293344132444519517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH2) = N3.frac (-834798763249703108700816079314633592728975847222899964063166860408367685634075293344132444519517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-834798763249703108700816079314633592728975847222899964063166860408367685634075293344132444519517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH2)) = N3.frac (819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH2)) = q11EdgeS005G021082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P07AtanDown ^ 2) 1 4 q11EdgeS005G021082P07AtanH2 q11EdgeS005G021082P07AtanH1 q11EdgeS005G021082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3f3b808928a3bfd : q11EdgeS005G021082P07AtanH0 = N3.frac (992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanH0_exact : hsum (-q11EdgeS005G021082P07AtanDown ^ 2) 0 6 = q11EdgeS005G021082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge8 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (-6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082P07AtanH0 = N3.frac (992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3f3b808928a3bfd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082P07AtanH1 = N3.frac (819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40fd5acd6918e040
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6158415488776776098721 : Int) * (819850612539801272395980908637333663343854313565642616537421518430329491368644385878808006137023209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1682993570249413177569401563470950161950625016514021450533269636434365157726283081836075848287327388879319502015750738563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH1) = N3.frac (-1682993570249413177569401563470950161950625016514021450533269636434365157726283081836075848287327388879319502015750738563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1682993570249413177569401563470950161950625016514021450533269636434365157726283081836075848287327388879319502015750738563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH1)) = N3.frac (992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082P07AtanDown ^ 2)) * q11EdgeS005G021082P07AtanH1)) = q11EdgeS005G021082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082P07AtanDown ^ 2) 0 5 q11EdgeS005G021082P07AtanH1 q11EdgeS005G021082P07AtanH0 q11EdgeS005G021082P07AtanH1_exact hBridge33
theorem q11EdgeS005G021082P07AtanP0_exact : (q11EdgeS005G021082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G021082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b98ba45849184e4 : q11EdgeS005G021082P07AtanP1 = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanP1_exact : (q11EdgeS005G021082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G021082P07AtanP1 = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b98ba45849184e4
  have hBridge2 : q11EdgeS005G021082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge10 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6158415488776776098721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P07AtanP0 * (q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6158415488776776098721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6158415488776776098721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P07AtanP0 * (q11EdgeS005G021082P07AtanDown ^ 2)) = q11EdgeS005G021082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07AtanDown ^ 2) 0 q11EdgeS005G021082P07AtanP0 q11EdgeS005G021082P07AtanP1 q11EdgeS005G021082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0d6b7739410c4682 : q11EdgeS005G021082P07AtanP2 = N3.frac (37926081332405698058746627889240216737835841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanP2_exact : (q11EdgeS005G021082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G021082P07AtanP2 = N3.frac (37926081332405698058746627889240216737835841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d6b7739410c4682
  have hBridge2 : q11EdgeS005G021082P07AtanP1 = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b98ba45849184e4
  have hBridge3 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge10 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6158415488776776098721 : Int) * (6158415488776776098721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (37926081332405698058746627889240216737835841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P07AtanP1 * (q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (37926081332405698058746627889240216737835841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37926081332405698058746627889240216737835841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (37926081332405698058746627889240216737835841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P07AtanP1 * (q11EdgeS005G021082P07AtanDown ^ 2)) = q11EdgeS005G021082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07AtanDown ^ 2) 1 q11EdgeS005G021082P07AtanP1 q11EdgeS005G021082P07AtanP2 q11EdgeS005G021082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_038eeaf8f4096471 : q11EdgeS005G021082P07AtanP3 = N3.frac (233564566706095000721598210792573587993583389266338017804508059361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanP3_exact : (q11EdgeS005G021082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G021082P07AtanP3 = N3.frac (233564566706095000721598210792573587993583389266338017804508059361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_038eeaf8f4096471
  have hBridge2 : q11EdgeS005G021082P07AtanP2 = N3.frac (37926081332405698058746627889240216737835841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0d6b7739410c4682
  have hBridge3 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge10 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37926081332405698058746627889240216737835841 : Int) * (6158415488776776098721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (233564566706095000721598210792573587993583389266338017804508059361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P07AtanP2 * (q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (233564566706095000721598210792573587993583389266338017804508059361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233564566706095000721598210792573587993583389266338017804508059361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (233564566706095000721598210792573587993583389266338017804508059361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P07AtanP2 * (q11EdgeS005G021082P07AtanDown ^ 2)) = q11EdgeS005G021082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07AtanDown ^ 2) 2 q11EdgeS005G021082P07AtanP2 q11EdgeS005G021082P07AtanP3 q11EdgeS005G021082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3f07c2616c1a511e : q11EdgeS005G021082P07AtanP4 = N3.frac (1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanP4_exact : (q11EdgeS005G021082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G021082P07AtanP4 = N3.frac (1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f07c2616c1a511e
  have hBridge2 : q11EdgeS005G021082P07AtanP3 = N3.frac (233564566706095000721598210792573587993583389266338017804508059361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_038eeaf8f4096471
  have hBridge3 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge10 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233564566706095000721598210792573587993583389266338017804508059361 : Int) * (6158415488776776098721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P07AtanP3 * (q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P07AtanP3 * (q11EdgeS005G021082P07AtanDown ^ 2)) = q11EdgeS005G021082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07AtanDown ^ 2) 3 q11EdgeS005G021082P07AtanP3 q11EdgeS005G021082P07AtanP4 q11EdgeS005G021082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ffb9e60c1a6836e0 : q11EdgeS005G021082P07AtanP5 = N3.frac (8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanP5_exact : (q11EdgeS005G021082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G021082P07AtanP5 = N3.frac (8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ffb9e60c1a6836e0
  have hBridge2 : q11EdgeS005G021082P07AtanP4 = N3.frac (1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f07c2616c1a511e
  have hBridge3 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge10 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1438387645232251969368682837530998677702923898118309916985796940869875791165040264177281 : Int) * (6158415488776776098721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P07AtanP4 * (q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P07AtanP4 * (q11EdgeS005G021082P07AtanDown ^ 2)) = q11EdgeS005G021082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07AtanDown ^ 2) 4 q11EdgeS005G021082P07AtanP4 q11EdgeS005G021082P07AtanP5 q11EdgeS005G021082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2be088c78e772bd5 : q11EdgeS005G021082P07AtanP6 = N3.frac (54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanP6_exact : (q11EdgeS005G021082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G021082P07AtanP6 = N3.frac (54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2be088c78e772bd5
  have hBridge2 : q11EdgeS005G021082P07AtanP5 = N3.frac (8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ffb9e60c1a6836e0
  have hBridge3 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (78475572561 : Int) * (78475572561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6158415488776776098721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082P07AtanDown ^ 2) = (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanDown) := pow_two q11EdgeS005G021082P07AtanDown
  have hBridge10 : (q11EdgeS005G021082P07AtanDown ^ 2) = N3.frac (6158415488776776098721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8858188753263455028790592449542164584724924229826220724544424606890295984243035964226002183978639545901357601 : Int) * (6158415488776776098721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082P07AtanP5 * (q11EdgeS005G021082P07AtanDown ^ 2)) = N3.frac (54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082P07AtanP5 * (q11EdgeS005G021082P07AtanDown ^ 2)) = q11EdgeS005G021082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082P07AtanDown ^ 2) 5 q11EdgeS005G021082P07AtanP5 q11EdgeS005G021082P07AtanP6 q11EdgeS005G021082P07AtanP5_exact hBridge19
def q11EdgeS005G021082P07AtanSeries : QI := ⟨((1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711 : Rat) / (5005 * 2 ^ 520)), ((1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G021082P07AtanShifted : QI := ⟨((1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G021082P07AtanPositive : QI := ⟨((1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G021082P07AtanValue : QI := ⟨((-392939837635 : Rat) / 549755813888), ((-196469918817 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bb90fa6cd481a8d5 : q11EdgeS005G021082P07AtanSeries.lo = N3.frac (1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c3ab9d85c317916 : q11EdgeS005G021082P07AtanSeries.hi = N3.frac (1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanSeries_exact : atser q11EdgeS005G021082P07AtanRatio = q11EdgeS005G021082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082P07AtanRatio q11EdgeS005G021082P07AtanDown q11EdgeS005G021082P07AtanUp q11EdgeS005G021082P07AtanH0 q11EdgeS005G021082P07AtanP6 q11EdgeS005G021082P07AtanSeries
    q11EdgeS005G021082P07AtanDown_exact q11EdgeS005G021082P07AtanUp_exact q11EdgeS005G021082P07AtanH0_exact q11EdgeS005G021082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P07AtanDown = N3.frac (78475572561) (1099511627776) := by simp only [q11EdgeS005G021082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082P07AtanUp = N3.frac (39237786281) (549755813888) := by simp only [q11EdgeS005G021082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082P07AtanH0 = N3.frac (992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3f3b808928a3bfd
  have hBridge7 : q11EdgeS005G021082P07AtanP6 = N3.frac (54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2be088c78e772bd5
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (78475572561 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (78475572561 : Int) * (992483209493210393839959479657688621454986105222737030989270582631714969318757576850577385164565737713943401707492034211197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (77885688122158596298627127567176746854534823495653680942420209219777894414644048960506019444227523476025059682143462428070284572165517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanH0) = N3.frac (77885688122158596298627127567176746854534823495653680942420209219777894414644048960506019444227523476025059682143462428070284572165517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (78475572561 : Int) * (54552406820605901295189695904321710025436703245304586970717703565324566422458474808503704146740249737465560886687271850802299728321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4281031359827649717075462861199122868588759161239524297366692328387916415801504219844123014604791059891739823601790501042768638395525222200081 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanP6) = N3.frac (4281031359827649717075462861199122868588759161239524297366692328387916415801504219844123014604791059891739823601790501042768638395525222200081) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4281031359827649717075462861199122868588759161239524297366692328387916415801504219844123014604791059891739823601790501042768638395525222200081 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4281031359827649717075462861199122868588759161239524297366692328387916415801504219844123014604791059891739823601790501042768638395525222200081 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanP6) / (13 : Rat)) = N3.frac (4281031359827649717075462861199122868588759161239524297366692328387916415801504219844123014604791059891739823601790501042768638395525222200081) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((77885688122158596298627127567176746854534823495653680942420209219777894414644048960506019444227523476025059682143462428070284572165517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4281031359827649717075462861199122868588759161239524297366692328387916415801504219844123014604791059891739823601790501042768638395525222200081 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanH0) - ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanP6) / (13 : Rat))) = N3.frac (1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((77885688122158596298627127567176746854534823495653680942420209219777894414644048960506019444227523476025059682143462428070284572165517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4281031359827649717075462861199122868588759161239524297366692328387916415801504219844123014604791059891739823601790501042768638395525222200081 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1224054251541291248969064114512022744223581161608000566309643814087440043328793971483276856198651167848081218593789392308636000747839107495930234256555230760081 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanH0) + ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanP6) / (13 : Rat))) = N3.frac (1224054251541291248969064114512022744223581161608000566309643814087440043328793971483276856198651167848081218593789392308636000747839107495930234256555230760081) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((39237786281 : Int) * 1099511627776 - (78475572561 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082P07AtanUp - q11EdgeS005G021082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1224054251541291248969064114512022744223581161608000566309643814087440043328793971483276856198651167848081218593789392308636000747839107495930234256555230760081 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanH0) + ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P07AtanUp - q11EdgeS005G021082P07AtanDown)) = N3.frac (1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082P07AtanSeries.lo = N3.frac (1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb90fa6cd481a8d5
  have hBridge52 : q11EdgeS005G021082P07AtanSeries.hi = N3.frac (1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c3ab9d85c317916
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanH0) - ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanP6) / (13 : Rat))) = q11EdgeS005G021082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanH0) + ((q11EdgeS005G021082P07AtanDown * q11EdgeS005G021082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G021082P07AtanUp - q11EdgeS005G021082P07AtanDown)) = q11EdgeS005G021082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0abe5b8628c6f52e : q11EdgeS005G021082P07AtanShifted.lo = N3.frac (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_80740cfc61fabfcf : q11EdgeS005G021082P07AtanShifted.hi = N3.frac (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanShifted_exact : atanS q11EdgeS005G021082P07AtanReduced = q11EdgeS005G021082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082P07AtanReduced q11EdgeS005G021082P07AtanRatio q11EdgeS005G021082P07AtanIndex q11EdgeS005G021082P07AtanSeries q11EdgeS005G021082P07AtanShifted
    q11EdgeS005G021082P07AtanIndex_exact q11EdgeS005G021082P07AtanRatio_exact q11EdgeS005G021082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082P07AtanSeries.lo = N3.frac (1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb90fa6cd481a8d5
  have hBridge9 : q11EdgeS005G021082P07AtanSeries.hi = N3.frac (1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c3ab9d85c317916
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1224054251541287952574917047221740596117178038283391752965089659653731070975701112787636689040401887873359972904673275668971827369153304564078669702134136697711 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G021082P07AtanSeries.lo) = N3.frac (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1224054251556915600463395655630087638358695958968272300013681994697490123911718957036069783127353299893913995909444326098898640895430824614205072124513213090961 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G021082P07AtanSeries.hi) = N3.frac (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082P07AtanShifted.lo = N3.frac (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0abe5b8628c6f52e
  have hBridge21 : q11EdgeS005G021082P07AtanShifted.hi = N3.frac (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80740cfc61fabfcf
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G021082P07AtanSeries.lo) = q11EdgeS005G021082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G021082P07AtanSeries.hi) = q11EdgeS005G021082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_73eeb02924246dd7 : q11EdgeS005G021082P07AtanPositive.lo = N3.frac (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f830bd6abd993f35 : q11EdgeS005G021082P07AtanPositive.hi = N3.frac (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G021082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082P07AtanPositive_exact : atanP q11EdgeS005G021082P07AtanMagnitude = q11EdgeS005G021082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082P07AtanMagnitude q11EdgeS005G021082P07AtanReduced q11EdgeS005G021082P07AtanShifted q11EdgeS005G021082P07AtanPositive
    q11EdgeS005G021082P07AtanReduced_exact q11EdgeS005G021082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P07AtanMagnitude = N3.frac (2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2932467419106250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (2544876746087345188933 : Int) * 1 ≤ (1 : Int) * 2932467419106250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P07AtanShifted.lo = N3.frac (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0abe5b8628c6f52e
  have hBridge10 : q11EdgeS005G021082P07AtanShifted.hi = N3.frac (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80740cfc61fabfcf
  have hBridge11 : q11EdgeS005G021082P07AtanPositive.lo = N3.frac (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73eeb02924246dd7
  have hBridge12 : q11EdgeS005G021082P07AtanPositive.hi = N3.frac (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f830bd6abd993f35
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G021082P07AtanShifted.lo = q11EdgeS005G021082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G021082P07AtanShifted.hi = q11EdgeS005G021082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G021082P07AtanValue_exact : atanI q11EdgeS005G021082P07AtanArgument = q11EdgeS005G021082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082P07AtanArgument q11EdgeS005G021082P07AtanMagnitude q11EdgeS005G021082P07AtanPositive q11EdgeS005G021082P07AtanValue
    q11EdgeS005G021082P07AtanMagnitude_exact q11EdgeS005G021082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P07AtanArgument = N3.frac (-2544876746087345188933) (2932467419106250000000) := by simp only [q11EdgeS005G021082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2932467419106250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2544876746087345188933 : Int) * 1 < (0 : Int) * 2932467419106250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G021082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082P07AtanPositive.lo = N3.frac (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73eeb02924246dd7
  have hBridge10 : q11EdgeS005G021082P07AtanPositive.hi = N3.frac (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f830bd6abd993f35
  have hBridge11 : (-q11EdgeS005G021082P07AtanPositive.hi) = N3.frac (-1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-785879675270 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 930847501737352530927062164973454630375912227419770846276182379425172237591035414864601522494115713140440132421657120424206336594625925720243525116949270771383878386697895936 rfl
  have hInt14 : (-1171003368249963142970515573582583342594586058351175994578195554681352170959229882173174573006675954940840040837505432850394129813623040976719617601784250736491027500259057089 : Int) * 1099511627776 < ((-785879675270 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 707484497514666475014539278288758745308517116624783080860204950306942727509504199854475158714999317513578652984186695115906900306589713502947402941533417228616121613302104063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G021082P07AtanPositive.hi)) = N3.frac (-785879675270) 1099511627776 := root129_rdn_cert (-785879675270 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G021082P07AtanPositive.lo) = N3.frac (-1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-785879675268 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 931193155517633137359647369932770393175880469869119276392351738730384508828773573978304965647190095827500143779735479514752552508877130870528755466796792249802289994293837823 rfl
  have hInt19 : (-1171003368248472774327169000272415658702025087335762544949860641724888578933184322380174836611469117640444959459948981009635091122528194165676421858476339121654242517024793151 : Int) * 1099511627776 ≤ (-785879675268 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 707138843734385868581954073329442982508548874175434650744035591001730456271766040740771715561924934826518641626108336025360684392338508352662172591685895750197710005706162176 rfl
  have hBridge20 : (rup (-q11EdgeS005G021082P07AtanPositive.lo)) = N3.frac (-785879675268) 1099511627776 := root129_rup_cert (-785879675268 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G021082P07AtanValue.lo = N3.frac (-392939837635) (549755813888) := by simp only [q11EdgeS005G021082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G021082P07AtanValue.hi = N3.frac (-196469918817) (274877906944) := by simp only [q11EdgeS005G021082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-785879675270 : Int) * 549755813888 = (-392939837635 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G021082P07AtanPositive.hi)) = q11EdgeS005G021082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-785879675268 : Int) * 274877906944 = (-196469918817 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G021082P07AtanPositive.lo)) = q11EdgeS005G021082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G021082P07 : EV := ⟨⟨((-817796015 : Rat) / 549755813888), ((-817795945 : Rat) / 549755813888)⟩, ⟨((98014293001 : Rat) / 549755813888), ((196028586177 : Rat) / 1099511627776)⟩, ⟨((-392939837635 : Rat) / 549755813888), ((-196469918817 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G021082P07AtU_exact : edge q11EdgeS005G021082P07U q11EdgeS005G021082Y = q11EdgeS005G021082P07 := by
  refine q11Edge082_exact q11EdgeS005G021082P07U q11EdgeS005G021082Y q11EdgeS005G021082P07LogArgument q11EdgeS005G021082P07AtanArgument q11EdgeS005G021082P07LogValue q11EdgeS005G021082P07AtanValue q11EdgeS005G021082P07
    q11EdgeS005G021082P07LogArgument_exact q11EdgeS005G021082P07AtanArgument_exact q11EdgeS005G021082P07LogValue_exact q11EdgeS005G021082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082P07U = N3.frac (-2544876746087345188933) (3248707454585433805625) := by simp only [q11EdgeS005G021082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (3248707454585433805625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2544876746087345188933 : Int) * 1 < (0 : Int) * 3248707454585433805625 := by decide +kernel
  have hBridge19 : q11EdgeS005G021082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082P07LogValue.lo = N3.frac (98014293001) (274877906944) := by simp only [q11EdgeS005G021082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082P07LogValue.hi = N3.frac (196028586177) (549755813888) := by simp only [q11EdgeS005G021082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (98014293001 : Int) * (549755813888 : Int) = (98014293001 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.lo) = N3.frac (98014293001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (196028586177 : Int) * (1099511627776 : Int) = (196028586177 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.hi) = N3.frac (196028586177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082P07AtanValue.lo = N3.frac (-392939837635) (549755813888) := by simp only [q11EdgeS005G021082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082P07AtanValue.hi = N3.frac (-196469918817) (274877906944) := by simp only [q11EdgeS005G021082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((196028586177 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-903483041599 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.hi) - (1 : Rat)) = N3.frac (-903483041599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3248707454585433805625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2544876746087345188933 : Int) * (-903483041599 : Int) * (3571991621559255918881842135040000 : Int) = (2299252983049560653820226153423867 : Int) * 3248707454585433805625 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.hi) - (1 : Rat))) = N3.frac (2299252983049560653820226153423867) (3571991621559255918881842135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (-392939837635 : Int) * (22324947634745349493011513344 : Int) = (-14403540894169217147671484375 : Int) * 5197931927336694089 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082P07AtanValue.lo) = N3.frac (-14403540894169217147671484375) (22324947634745349493011513344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (22324947634745349493011513344 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3571991621559255918881842135040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2299252983049560653820226153423867 : Int) * 22324947634745349493011513344 + (-14403540894169217147671484375 : Int) * 3571991621559255918881842135040000) * (3571991621559255918881842135040000 : Int) = (-5313560017514089807211346576133 : Int) * 3571991621559255918881842135040000 * 22324947634745349493011513344 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P07AtanValue.lo)) = N3.frac (-5313560017514089807211346576133) (3571991621559255918881842135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((98014293001 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-451741520887 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.lo) - (1 : Rat)) = N3.frac (-451741520887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3248707454585433805625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1785995810779627959440921067520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2544876746087345188933 : Int) * (-451741520887 : Int) * (1785995810779627959440921067520000 : Int) = (1149626491747457042192755780743571 : Int) * 3248707454585433805625 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.lo) - (1 : Rat))) = N3.frac (1149626491747457042192755780743571) (1785995810779627959440921067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (-196469918817 : Int) * (11162473817372674746505756672 : Int) = (-7201770447066280652466328125 : Int) * 5197931927336694089 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082P07AtanValue.hi) = N3.frac (-7201770447066280652466328125) (11162473817372674746505756672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1785995810779627959440921067520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11162473817372674746505756672 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1785995810779627959440921067520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1149626491747457042192755780743571 : Int) * 11162473817372674746505756672 + (-7201770447066280652466328125 : Int) * 1785995810779627959440921067520000) * (1785995810779627959440921067520000 : Int) = (-2656779783147862201856719256429 : Int) * 1785995810779627959440921067520000 * 11162473817372674746505756672 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P07AtanValue.hi)) = N3.frac (-2656779783147862201856719256429) (1785995810779627959440921067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3571991621559255918881842135040000 : Nat) := by decide +kernel
  have hInt79 : (-1635592030 : Int) * 3571991621559255918881842135040000 ≤ (-5313560017514089807211346576133 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-5313560017514089807211346576133 : Int) * 1099511627776 < ((-1635592030 : Int)+1) * 3571991621559255918881842135040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P07AtanValue.lo))) = N3.frac (-1635592030) 1099511627776 := root129_rdn_cert (-1635592030 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1785995810779627959440921067520000 : Nat) := by decide +kernel
  have hInt83 : ((-1635591890 : Int)-1) * 1785995810779627959440921067520000 < (-2656779783147862201856719256429 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2656779783147862201856719256429 : Int) * 1099511627776 ≤ (-1635591890 : Int) * 1785995810779627959440921067520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P07AtanValue.hi))) = N3.frac (-1635591890) 1099511627776 := root129_rup_cert (-1635591890 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082P07.g.lo = N3.frac (-817796015) (549755813888) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-1635592030 : Int) * 549755813888 = (-817796015 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P07AtanValue.lo))) = q11EdgeS005G021082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082P07.g.hi = N3.frac (-817795945) (549755813888) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1635591890 : Int) * 549755813888 = (-817795945 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082P07AtanValue.hi))) = q11EdgeS005G021082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082P07.l.lo = N3.frac (98014293001) (549755813888) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (98014293001 : Int) * 549755813888 = (98014293001 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.lo) = q11EdgeS005G021082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082P07.l.hi = N3.frac (196028586177) (1099511627776) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (196028586177 : Int) * 1099511627776 = (196028586177 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082P07LogValue.hi) = q11EdgeS005G021082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082P07.a.lo = N3.frac (-392939837635) (549755813888) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-392939837635 : Int) * 549755813888 = (-392939837635 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082P07AtanValue.lo = q11EdgeS005G021082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082P07.a.hi = N3.frac (-196469918817) (274877906944) := by simp only [q11EdgeS005G021082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-196469918817 : Int) * 274877906944 = (-196469918817 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082P07AtanValue.hi = q11EdgeS005G021082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082P07_exact : edge (q11EdgeS005G021082X - pinnedEdge 7) q11EdgeS005G021082Y = q11EdgeS005G021082P07 := by
  rw [q11EdgeS005G021082P07U_exact]
  exact q11EdgeS005G021082P07AtU_exact

end Li2Lean.P0.Q11Data
end
