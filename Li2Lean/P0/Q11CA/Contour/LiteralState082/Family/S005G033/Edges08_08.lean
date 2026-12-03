/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G033.Coordinates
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

def q11EdgeS005G033082P08U : Rat := ((-264639137028750518635441 : Rat) / 198130364968397742205000)
def q11EdgeS005G033082P08LogArgument : Rat := ((75097847581975666880283842530640840220661264481 : Rat) / 39255641522510491257503812347741638262025000000)
def q11EdgeS005G033082P08AtanArgument : Rat := ((-264639137028750518635441 : Rat) / 71161609977950000000000)
theorem q11EdgeS005G033082P08U_exact : q11EdgeS005G033082X - pinnedEdge 8 = q11EdgeS005G033082P08U := by
  have hBridge1 : q11EdgeS005G033082X = N3.frac (-16976180818253340879191) (198130364968397742205000) := by simp only [q11EdgeS005G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-16976180818253340879191 : Int) * 32 - (40 : Int) * 198130364968397742205000) * (198130364968397742205000 : Int) = (-264639137028750518635441 : Int) * 198130364968397742205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082X - pinnedEdge 8) = N3.frac (-264639137028750518635441) (198130364968397742205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G033082P08U = N3.frac (-264639137028750518635441) (198130364968397742205000) := by simp only [q11EdgeS005G033082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-264639137028750518635441 : Int) * 198130364968397742205000 = (-264639137028750518635441 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G033082X - pinnedEdge 8) = q11EdgeS005G033082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G033082P08LogArgument_exact : q11EdgeS005G033082P08U ^ 2 + q11EdgeS005G033082Y ^ 2 = q11EdgeS005G033082P08LogArgument := by
  have hBridge1 : q11EdgeS005G033082P08U = N3.frac (-264639137028750518635441) (198130364968397742205000) := by simp only [q11EdgeS005G033082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-264639137028750518635441 : Int) * (-264639137028750518635441 : Int) * (39255641522510491257503812347741638262025000000 : Int) = (70033872847321793880797640030640840220661264481 : Int) * 198130364968397742205000 * 198130364968397742205000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P08U * q11EdgeS005G033082P08U) = N3.frac (70033872847321793880797640030640840220661264481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08U ^ 2) = (q11EdgeS005G033082P08U * q11EdgeS005G033082P08U) := pow_two q11EdgeS005G033082P08U
  have hBridge8 : (q11EdgeS005G033082P08U ^ 2) = N3.frac (70033872847321793880797640030640840220661264481) (39255641522510491257503812347741638262025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14232321995590000000 : Int) * (14232321995590000000 : Int) * (1570225660900419650300152493909665530481 : Int) = (202558989386154919979448100000000000000 : Int) * 39626072993679548441 * 39626072993679548441 := by decide +kernel
  have hBridge14 : (q11EdgeS005G033082Y * q11EdgeS005G033082Y) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G033082Y ^ 2) = (q11EdgeS005G033082Y * q11EdgeS005G033082Y) := pow_two q11EdgeS005G033082Y
  have hBridge16 : (q11EdgeS005G033082Y ^ 2) = N3.frac (202558989386154919979448100000000000000) (1570225660900419650300152493909665530481) := hBridge15.trans hBridge14
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1570225660900419650300152493909665530481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((70033872847321793880797640030640840220661264481 : Int) * 1570225660900419650300152493909665530481 + (202558989386154919979448100000000000000 : Int) * 39255641522510491257503812347741638262025000000) * (39255641522510491257503812347741638262025000000 : Int) = (75097847581975666880283842530640840220661264481 : Int) * 39255641522510491257503812347741638262025000000 * 1570225660900419650300152493909665530481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G033082P08U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = N3.frac (75097847581975666880283842530640840220661264481) (39255641522510491257503812347741638262025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G033082P08LogArgument = N3.frac (75097847581975666880283842530640840220661264481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (75097847581975666880283842530640840220661264481 : Int) * 39255641522510491257503812347741638262025000000 = (75097847581975666880283842530640840220661264481 : Int) * 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G033082P08U ^ 2) + (q11EdgeS005G033082Y ^ 2)) = q11EdgeS005G033082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G033082P08AtanArgument_exact : q11EdgeS005G033082P08U / q11EdgeS005G033082Y = q11EdgeS005G033082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G033082P08U = N3.frac (-264639137028750518635441) (198130364968397742205000) := by simp only [q11EdgeS005G033082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14232321995590000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-264639137028750518635441 : Int) * 39626072993679548441 * (71161609977950000000000 : Int) = (-264639137028750518635441 : Int) * 198130364968397742205000 * (14232321995590000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P08U / q11EdgeS005G033082Y) = N3.frac (-264639137028750518635441) (71161609977950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G033082P08AtanArgument = N3.frac (-264639137028750518635441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-264639137028750518635441 : Int) * 71161609977950000000000 = (-264639137028750518635441 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P08U / q11EdgeS005G033082Y) = q11EdgeS005G033082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G033082P08LogK : Int := 1
def q11EdgeS005G033082P08LogDown : Rat := ((1051708154991 : Rat) / 1099511627776)
def q11EdgeS005G033082P08LogUp : Rat := ((65731759687 : Rat) / 68719476736)
def q11EdgeS005G033082P08LogY : Rat := ((-47803472785 : Rat) / 2151219782767)
theorem q11EdgeS005G033082P08LogK_exact : logRed q11EdgeS005G033082P08LogArgument = q11EdgeS005G033082P08LogK := by
  have hBridge1 : q11EdgeS005G033082P08LogArgument = N3.frac (75097847581975666880283842530640840220661264481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (39255641522510491257503812347741638262025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-10133945778973922661148369338455942837195626079 : Int) * 75097847581975666880283842530640840220661264481 + (19386704330815357468890397614234252839796759464 : Int) * 39255641522510491257503812347741638262025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G033082P08LogArgument.num = (75097847581975666880283842530640840220661264481 : Int) ∧ q11EdgeS005G033082P08LogArgument.den = (39255641522510491257503812347741638262025000000 : Nat) := N3.canonical hInt2 (-10133945778973922661148369338455942837195626079) (19386704330815357468890397614234252839796759464) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 155 ≤ 75097847581975666880283842530640840220661264481 := by decide +kernel
  have hInt6 : (75097847581975666880283842530640840220661264481 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 75097847581975666880283842530640840220661264481 = 155 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 154 ≤ 39255641522510491257503812347741638262025000000 := by decide +kernel
  have hInt9 : (39255641522510491257503812347741638262025000000 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 39255641522510491257503812347741638262025000000 = 154 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (78511283045020982515007624695483276524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (75097847581975666880283842530640840220661264481 : Int) * 1 * (78511283045020982515007624695483276524050000000 : Int) = (75097847581975666880283842530640840220661264481 : Int) * 39255641522510491257503812347741638262025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P08LogArgument / pow2z (1 : Int)) = N3.frac (75097847581975666880283842530640840220661264481) (78511283045020982515007624695483276524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (78511283045020982515007624695483276524050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (75097847581975666880283842530640840220661264481 : Int) * 3 ≤ (4 : Int) * 78511283045020982515007624695483276524050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G033082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (78511283045020982515007624695483276524050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 78511283045020982515007624695483276524050000000 ≤ (75097847581975666880283842530640840220661264481 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G033082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (155 : Int) - 154 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G033082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G033082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75097847581975666880283842530640840220661264481 : Int) - (Nat.log2 39255641522510491257503812347741638262025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G033082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G033082P08LogDown_exact : rdn (q11EdgeS005G033082P08LogArgument / pow2z q11EdgeS005G033082P08LogK) = q11EdgeS005G033082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogArgument = N3.frac (75097847581975666880283842530640840220661264481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (78511283045020982515007624695483276524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75097847581975666880283842530640840220661264481 : Int) * 1 * (78511283045020982515007624695483276524050000000 : Int) = (75097847581975666880283842530640840220661264481 : Int) * 39255641522510491257503812347741638262025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P08LogArgument / pow2z q11EdgeS005G033082P08LogK) = N3.frac (75097847581975666880283842530640840220661264481) (78511283045020982515007624695483276524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78511283045020982515007624695483276524050000000 : Nat) := by decide +kernel
  have hInt17 : (1051708154991 : Int) * 78511283045020982515007624695483276524050000000 ≤ (75097847581975666880283842530640840220661264481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (75097847581975666880283842530640840220661264481 : Int) * 1099511627776 < ((1051708154991 : Int)+1) * 78511283045020982515007624695483276524050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G033082P08LogArgument / pow2z q11EdgeS005G033082P08LogK)) = N3.frac (1051708154991) 1099511627776 := root129_rdn_cert (1051708154991 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P08LogDown = N3.frac (1051708154991) (1099511627776) := by simp only [q11EdgeS005G033082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1051708154991 : Int) * 1099511627776 = (1051708154991 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G033082P08LogArgument / pow2z q11EdgeS005G033082P08LogK)) = q11EdgeS005G033082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P08LogUp_exact : rup (q11EdgeS005G033082P08LogArgument / pow2z q11EdgeS005G033082P08LogK) = q11EdgeS005G033082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G033082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G033082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogArgument = N3.frac (75097847581975666880283842530640840220661264481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (39255641522510491257503812347741638262025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (78511283045020982515007624695483276524050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75097847581975666880283842530640840220661264481 : Int) * 1 * (78511283045020982515007624695483276524050000000 : Int) = (75097847581975666880283842530640840220661264481 : Int) * 39255641522510491257503812347741638262025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P08LogArgument / pow2z q11EdgeS005G033082P08LogK) = N3.frac (75097847581975666880283842530640840220661264481) (78511283045020982515007624695483276524050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78511283045020982515007624695483276524050000000 : Nat) := by decide +kernel
  have hInt17 : ((1051708154992 : Int)-1) * 78511283045020982515007624695483276524050000000 < (75097847581975666880283842530640840220661264481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (75097847581975666880283842530640840220661264481 : Int) * 1099511627776 ≤ (1051708154992 : Int) * 78511283045020982515007624695483276524050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G033082P08LogArgument / pow2z q11EdgeS005G033082P08LogK)) = N3.frac (1051708154992) 1099511627776 := root129_rup_cert (1051708154992 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G033082P08LogUp = N3.frac (65731759687) (68719476736) := by simp only [q11EdgeS005G033082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1051708154992 : Int) * 68719476736 = (65731759687 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G033082P08LogArgument / pow2z q11EdgeS005G033082P08LogK)) = q11EdgeS005G033082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G033082P08LogY_exact : logCoordinate q11EdgeS005G033082P08LogDown = q11EdgeS005G033082P08LogY := by
  have hBridge1 : q11EdgeS005G033082P08LogDown = N3.frac (1051708154991) (1099511627776) := by simp only [q11EdgeS005G033082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1051708154991 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-47803472785 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G033082P08LogDown - (1 : Rat)) = N3.frac (-47803472785) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1051708154991 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2151219782767 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G033082P08LogDown + (1 : Rat)) = N3.frac (2151219782767) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-47803472785 : Int) * 1099511627776 * (2151219782767 : Int) = (-47803472785 : Int) * 1099511627776 * (2151219782767 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G033082P08LogDown - (1 : Rat)) / (q11EdgeS005G033082P08LogDown + (1 : Rat))) = N3.frac (-47803472785) (2151219782767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G033082P08LogDown = ((q11EdgeS005G033082P08LogDown - (1 : Rat)) / (q11EdgeS005G033082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G033082P08LogDown = N3.frac (-47803472785) (2151219782767) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-47803472785 : Int) * 2151219782767 = (-47803472785 : Int) * 2151219782767 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G033082P08LogDown = q11EdgeS005G033082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G033082P08LogH0 : Rat := ((1471135124936074210183729684107746603761395532745984545066781888673610677090895153061820158601014236775344955210401410861947132 : Rat) / 1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157)
def q11EdgeS005G033082P08LogH1 : Rat := ((105978786597597928236602637004040713427031783866536716811642552598833104510893895230872067193634083911 : Rat) / 317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613)
def q11EdgeS005G033082P08LogH2 : Rat := ((68706076071207352766420673596440297363992884909733757758990832866983027428192 : Rat) / 343409208973218608463236213793144881956949428667872137527264143241074906596585)
def q11EdgeS005G033082P08LogH3 : Rat := ((2121002397572989787149810524530776666670156431304879 : Rat) / 14841314448977372033001129644424120791881320103384053)
def q11EdgeS005G033082P08LogH4 : Rat := ((50925778639541841492845204 : Rat) / 458146908823041768347452611)
def q11EdgeS005G033082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P08LogP1 : Rat := ((2285172010306235656225 : Rat) / 4627746553768098670176289)
def q11EdgeS005G033082P08LogP2 : Rat := ((5222011116687042400232484801643556381250625 : Rat) / 21416038165912513756134386211290217592902337811521)
def q11EdgeS005G033082P08LogP3 : Rat := ((11933193641361239223827393238855851115084470491961321433066390625 : Rat) / 99107996817667708070198041498743111675887281000828899719268151007525225569)
def q11EdgeS005G033082P08LogP4 : Rat := ((27269400102803051558826740496684626817550470488309732558868828184349649797039062890625 : Rat) / 458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441)
def q11EdgeS005G033082P08LogP5 : Rat := ((62315269852767518600161710778607023067841711052558234731157750569594383812226937674731136892519592275390625 : Rat) / 2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449)
def q11EdgeS005G033082P08LogP6 : Rat := ((142401110482224312098444143135873490795461586608387935981258572974122323140572697401121911739707615951055912700529938965087890625 : Rat) / 9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761)
theorem q11EdgeS005G033082P08LogH6_exact : hsum (q11EdgeS005G033082P08LogY ^ 2) 6 0 = q11EdgeS005G033082P08LogH6 := by
  have hBridge1 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge8 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G033082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G033082P08LogH5_exact : hsum (q11EdgeS005G033082P08LogY ^ 2) 5 1 = q11EdgeS005G033082P08LogH5 := by
  have hBridge1 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge8 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2285172010306235656225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4627746553768098670176289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH6)) = q11EdgeS005G033082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 5 0 q11EdgeS005G033082P08LogH6 q11EdgeS005G033082P08LogH5 q11EdgeS005G033082P08LogH6_exact hBridge32
theorem q11EdgeS005G033082P08LogH4_exact : hsum (q11EdgeS005G033082P08LogY ^ 2) 4 2 = q11EdgeS005G033082P08LogH4 := by
  have hBridge1 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge8 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogH4 = N3.frac (50925778639541841492845204) (458146908823041768347452611) := by simp only [q11EdgeS005G033082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50905212091449085371939179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2285172010306235656225 : Int) * (1 : Int) * (50905212091449085371939179 : Int) = (2285172010306235656225 : Int) * 4627746553768098670176289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH5) = N3.frac (2285172010306235656225) (50905212091449085371939179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50905212091449085371939179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (458146908823041768347452611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50905212091449085371939179 + (2285172010306235656225 : Int) * 9) * (458146908823041768347452611 : Int) = (50925778639541841492845204 : Int) * 9 * 50905212091449085371939179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH5)) = N3.frac (50925778639541841492845204) (458146908823041768347452611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (458146908823041768347452611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (458146908823041768347452611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50925778639541841492845204 : Int) * 458146908823041768347452611 = (50925778639541841492845204 : Int) * 458146908823041768347452611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH5)) = q11EdgeS005G033082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 4 1 q11EdgeS005G033082P08LogH5 q11EdgeS005G033082P08LogH4 q11EdgeS005G033082P08LogH5_exact hBridge32
theorem q11EdgeS005G033082P08LogH3_exact : hsum (q11EdgeS005G033082P08LogY ^ 2) 3 3 = q11EdgeS005G033082P08LogH3 := by
  have hBridge1 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge8 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogH3 = N3.frac (2121002397572989787149810524530776666670156431304879) (14841314448977372033001129644424120791881320103384053) := by simp only [q11EdgeS005G033082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P08LogH4 = N3.frac (50925778639541841492845204) (458146908823041768347452611) := by simp only [q11EdgeS005G033082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (458146908823041768347452611 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2120187778425338861857304234917731541697331443340579 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2285172010306235656225 : Int) * (50925778639541841492845204 : Int) * (2120187778425338861857304234917731541697331443340579 : Int) = (116374163950132184643755659006446424689283994900 : Int) * 4627746553768098670176289 * 458146908823041768347452611 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH4) = N3.frac (116374163950132184643755659006446424689283994900) (2120187778425338861857304234917731541697331443340579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2120187778425338861857304234917731541697331443340579 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14841314448977372033001129644424120791881320103384053 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2120187778425338861857304234917731541697331443340579 + (116374163950132184643755659006446424689283994900 : Int) * 7) * (14841314448977372033001129644424120791881320103384053 : Int) = (2121002397572989787149810524530776666670156431304879 : Int) * 7 * 2120187778425338861857304234917731541697331443340579 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH4)) = N3.frac (2121002397572989787149810524530776666670156431304879) (14841314448977372033001129644424120791881320103384053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14841314448977372033001129644424120791881320103384053 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14841314448977372033001129644424120791881320103384053 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2121002397572989787149810524530776666670156431304879 : Int) * 14841314448977372033001129644424120791881320103384053 = (2121002397572989787149810524530776666670156431304879 : Int) * 14841314448977372033001129644424120791881320103384053 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH4)) = q11EdgeS005G033082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 3 2 q11EdgeS005G033082P08LogH4 q11EdgeS005G033082P08LogH3 q11EdgeS005G033082P08LogH4_exact hBridge32
theorem q11EdgeS005G033082P08LogH2_exact : hsum (q11EdgeS005G033082P08LogY ^ 2) 2 4 = q11EdgeS005G033082P08LogH2 := by
  have hBridge1 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge8 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogH2 = N3.frac (68706076071207352766420673596440297363992884909733757758990832866983027428192) (343409208973218608463236213793144881956949428667872137527264143241074906596585) := by simp only [q11EdgeS005G033082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P08LogH3 = N3.frac (2121002397572989787149810524530776666670156431304879) (14841314448977372033001129644424120791881320103384053) := by simp only [q11EdgeS005G033082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14841314448977372033001129644424120791881320103384053 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68681841794643721692647242758628976391389885733574427505452828648214981319317 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2285172010306235656225 : Int) * (2121002397572989787149810524530776666670156431304879 : Int) * (68681841794643721692647242758628976391389885733574427505452828648214981319317 : Int) = (4846855312726214754686167562264194520599835231866050707600843753609221775 : Int) * 4627746553768098670176289 * 14841314448977372033001129644424120791881320103384053 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH3) = N3.frac (4846855312726214754686167562264194520599835231866050707600843753609221775) (68681841794643721692647242758628976391389885733574427505452828648214981319317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68681841794643721692647242758628976391389885733574427505452828648214981319317 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (343409208973218608463236213793144881956949428667872137527264143241074906596585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68681841794643721692647242758628976391389885733574427505452828648214981319317 + (4846855312726214754686167562264194520599835231866050707600843753609221775 : Int) * 5) * (343409208973218608463236213793144881956949428667872137527264143241074906596585 : Int) = (68706076071207352766420673596440297363992884909733757758990832866983027428192 : Int) * 5 * 68681841794643721692647242758628976391389885733574427505452828648214981319317 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH3)) = N3.frac (68706076071207352766420673596440297363992884909733757758990832866983027428192) (343409208973218608463236213793144881956949428667872137527264143241074906596585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (343409208973218608463236213793144881956949428667872137527264143241074906596585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (343409208973218608463236213793144881956949428667872137527264143241074906596585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (68706076071207352766420673596440297363992884909733757758990832866983027428192 : Int) * 343409208973218608463236213793144881956949428667872137527264143241074906596585 = (68706076071207352766420673596440297363992884909733757758990832866983027428192 : Int) * 343409208973218608463236213793144881956949428667872137527264143241074906596585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH3)) = q11EdgeS005G033082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 2 3 q11EdgeS005G033082P08LogH3 q11EdgeS005G033082P08LogH2 q11EdgeS005G033082P08LogH3_exact hBridge32
theorem q11EdgeS005G033082P08LogH1_exact : hsum (q11EdgeS005G033082P08LogY ^ 2) 1 5 = q11EdgeS005G033082P08LogH1 := by
  have hBridge1 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge8 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogH1 = N3.frac (105978786597597928236602637004040713427031783866536716811642552598833104510893895230872067193634083911) (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613) := by simp only [q11EdgeS005G033082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P08LogH2 = N3.frac (68706076071207352766420673596440297363992884909733757758990832866983027428192) (343409208973218608463236213793144881956949428667872137527264143241074906596585) := by simp only [q11EdgeS005G033082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (343409208973218608463236213793144881956949428667872137527264143241074906596585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2285172010306235656225 : Int) * (68706076071207352766420673596440297363992884909733757758990832866983027428192 : Int) * (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 : Int) = (31401040395178811948066308938080261459097149544434291715905878862315482104149297769265910237059040 : Int) * 4627746553768098670176289 * 343409208973218608463236213793144881956949428667872137527264143241074906596585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH2) = N3.frac (31401040395178811948066308938080261459097149544434291715905878862315482104149297769265910237059040) (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 + (31401040395178811948066308938080261459097149544434291715905878862315482104149297769265910237059040 : Int) * 3) * (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 : Int) = (105978786597597928236602637004040713427031783866536716811642552598833104510893895230872067193634083911 : Int) * 3 * 317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH2)) = N3.frac (105978786597597928236602637004040713427031783866536716811642552598833104510893895230872067193634083911) (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105978786597597928236602637004040713427031783866536716811642552598833104510893895230872067193634083911 : Int) * 317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 = (105978786597597928236602637004040713427031783866536716811642552598833104510893895230872067193634083911 : Int) * 317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH2)) = q11EdgeS005G033082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 1 4 q11EdgeS005G033082P08LogH2 q11EdgeS005G033082P08LogH1 q11EdgeS005G033082P08LogH2_exact hBridge32
theorem q11EdgeS005G033082P08LogH0_exact : hsum (q11EdgeS005G033082P08LogY ^ 2) 0 6 = q11EdgeS005G033082P08LogH0 := by
  have hBridge1 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge6 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge8 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G033082P08LogH0 = N3.frac (1471135124936074210183729684107746603761395532745984545066781888673610677090895153061820158601014236775344955210401410861947132) (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157) := by simp only [q11EdgeS005G033082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G033082P08LogH1 = N3.frac (105978786597597928236602637004040713427031783866536716811642552598833104510893895230872067193634083911) (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613) := by simp only [q11EdgeS005G033082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2285172010306235656225 : Int) * (105978786597597928236602637004040713427031783866536716811642552598833104510893895230872067193634083911 : Int) * (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 : Int) = (242179756819048402099917640136060560831382085725123527881563242614676515904937204390608935509104364111473358939011799495975 : Int) * 4627746553768098670176289 * 317842156671608248273963712085307899496718060150976847559779940159912367086369237799308403850191074613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH1) = N3.frac (242179756819048402099917640136060560831382085725123527881563242614676515904937204390608935509104364111473358939011799495975) (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 + (242179756819048402099917640136060560831382085725123527881563242614676515904937204390608935509104364111473358939011799495975 : Int) * 1) * (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 : Int) = (1471135124936074210183729684107746603761395532745984545066781888673610677090895153061820158601014236775344955210401410861947132 : Int) * 1 * 1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH1)) = N3.frac (1471135124936074210183729684107746603761395532745984545066781888673610677090895153061820158601014236775344955210401410861947132) (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1471135124936074210183729684107746603761395532745984545066781888673610677090895153061820158601014236775344955210401410861947132 : Int) * 1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 = (1471135124936074210183729684107746603761395532745984545066781888673610677090895153061820158601014236775344955210401410861947132 : Int) * 1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G033082P08LogY ^ 2) * q11EdgeS005G033082P08LogH1)) = q11EdgeS005G033082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 0 5 q11EdgeS005G033082P08LogH1 q11EdgeS005G033082P08LogH0 q11EdgeS005G033082P08LogH1_exact hBridge32
theorem q11EdgeS005G033082P08LogP0_exact : (q11EdgeS005G033082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P08LogP0 := by
  have hBridge1 : q11EdgeS005G033082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G033082P08LogP1_exact : (q11EdgeS005G033082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P08LogP1 := by
  have hBridge1 : q11EdgeS005G033082P08LogP1 = N3.frac (2285172010306235656225) (4627746553768098670176289) := by simp only [q11EdgeS005G033082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge10 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2285172010306235656225 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 1 * 4627746553768098670176289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P08LogP0 * (q11EdgeS005G033082P08LogY ^ 2)) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2285172010306235656225 : Int) * 4627746553768098670176289 = (2285172010306235656225 : Int) * 4627746553768098670176289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P08LogP0 * (q11EdgeS005G033082P08LogY ^ 2)) = q11EdgeS005G033082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 0 q11EdgeS005G033082P08LogP0 q11EdgeS005G033082P08LogP1 q11EdgeS005G033082P08LogP0_exact hBridge19
theorem q11EdgeS005G033082P08LogP2_exact : (q11EdgeS005G033082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P08LogP2 := by
  have hBridge1 : q11EdgeS005G033082P08LogP2 = N3.frac (5222011116687042400232484801643556381250625) (21416038165912513756134386211290217592902337811521) := by simp only [q11EdgeS005G033082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P08LogP1 = N3.frac (2285172010306235656225) (4627746553768098670176289) := by simp only [q11EdgeS005G033082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge10 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge9.trans hBridge8
  have hInt11 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21416038165912513756134386211290217592902337811521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2285172010306235656225 : Int) * (2285172010306235656225 : Int) * (21416038165912513756134386211290217592902337811521 : Int) = (5222011116687042400232484801643556381250625 : Int) * 4627746553768098670176289 * 4627746553768098670176289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P08LogP1 * (q11EdgeS005G033082P08LogY ^ 2)) = N3.frac (5222011116687042400232484801643556381250625) (21416038165912513756134386211290217592902337811521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21416038165912513756134386211290217592902337811521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21416038165912513756134386211290217592902337811521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5222011116687042400232484801643556381250625 : Int) * 21416038165912513756134386211290217592902337811521 = (5222011116687042400232484801643556381250625 : Int) * 21416038165912513756134386211290217592902337811521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P08LogP1 * (q11EdgeS005G033082P08LogY ^ 2)) = q11EdgeS005G033082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 1 q11EdgeS005G033082P08LogP1 q11EdgeS005G033082P08LogP2 q11EdgeS005G033082P08LogP1_exact hBridge19
theorem q11EdgeS005G033082P08LogP3_exact : (q11EdgeS005G033082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P08LogP3 := by
  have hBridge1 : q11EdgeS005G033082P08LogP3 = N3.frac (11933193641361239223827393238855851115084470491961321433066390625) (99107996817667708070198041498743111675887281000828899719268151007525225569) := by simp only [q11EdgeS005G033082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P08LogP2 = N3.frac (5222011116687042400232484801643556381250625) (21416038165912513756134386211290217592902337811521) := by simp only [q11EdgeS005G033082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge10 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge9.trans hBridge8
  have hInt11 : (21416038165912513756134386211290217592902337811521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (99107996817667708070198041498743111675887281000828899719268151007525225569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5222011116687042400232484801643556381250625 : Int) * (2285172010306235656225 : Int) * (99107996817667708070198041498743111675887281000828899719268151007525225569 : Int) = (11933193641361239223827393238855851115084470491961321433066390625 : Int) * 21416038165912513756134386211290217592902337811521 * 4627746553768098670176289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P08LogP2 * (q11EdgeS005G033082P08LogY ^ 2)) = N3.frac (11933193641361239223827393238855851115084470491961321433066390625) (99107996817667708070198041498743111675887281000828899719268151007525225569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99107996817667708070198041498743111675887281000828899719268151007525225569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (99107996817667708070198041498743111675887281000828899719268151007525225569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11933193641361239223827393238855851115084470491961321433066390625 : Int) * 99107996817667708070198041498743111675887281000828899719268151007525225569 = (11933193641361239223827393238855851115084470491961321433066390625 : Int) * 99107996817667708070198041498743111675887281000828899719268151007525225569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P08LogP2 * (q11EdgeS005G033082P08LogY ^ 2)) = q11EdgeS005G033082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 2 q11EdgeS005G033082P08LogP2 q11EdgeS005G033082P08LogP3 q11EdgeS005G033082P08LogP2_exact hBridge19
theorem q11EdgeS005G033082P08LogP4_exact : (q11EdgeS005G033082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P08LogP4 := by
  have hBridge1 : q11EdgeS005G033082P08LogP4 = N3.frac (27269400102803051558826740496684626817550470488309732558868828184349649797039062890625) (458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441) := by simp only [q11EdgeS005G033082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P08LogP3 = N3.frac (11933193641361239223827393238855851115084470491961321433066390625) (99107996817667708070198041498743111675887281000828899719268151007525225569) := by simp only [q11EdgeS005G033082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge10 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge9.trans hBridge8
  have hInt11 : (99107996817667708070198041498743111675887281000828899719268151007525225569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11933193641361239223827393238855851115084470491961321433066390625 : Int) * (2285172010306235656225 : Int) * (458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441 : Int) = (27269400102803051558826740496684626817550470488309732558868828184349649797039062890625 : Int) * 99107996817667708070198041498743111675887281000828899719268151007525225569 * 4627746553768098670176289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P08LogP3 * (q11EdgeS005G033082P08LogY ^ 2)) = N3.frac (27269400102803051558826740496684626817550470488309732558868828184349649797039062890625) (458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27269400102803051558826740496684626817550470488309732558868828184349649797039062890625 : Int) * 458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441 = (27269400102803051558826740496684626817550470488309732558868828184349649797039062890625 : Int) * 458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P08LogP3 * (q11EdgeS005G033082P08LogY ^ 2)) = q11EdgeS005G033082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 3 q11EdgeS005G033082P08LogP3 q11EdgeS005G033082P08LogP4 q11EdgeS005G033082P08LogP3_exact hBridge19
theorem q11EdgeS005G033082P08LogP5_exact : (q11EdgeS005G033082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P08LogP5 := by
  have hBridge1 : q11EdgeS005G033082P08LogP5 = N3.frac (62315269852767518600161710778607023067841711052558234731157750569594383812226937674731136892519592275390625) (2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449) := by simp only [q11EdgeS005G033082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P08LogP4 = N3.frac (27269400102803051558826740496684626817550470488309732558868828184349649797039062890625) (458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441) := by simp only [q11EdgeS005G033082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge10 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge9.trans hBridge8
  have hInt11 : (458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27269400102803051558826740496684626817550470488309732558868828184349649797039062890625 : Int) * (2285172010306235656225 : Int) * (2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449 : Int) = (62315269852767518600161710778607023067841711052558234731157750569594383812226937674731136892519592275390625 : Int) * 458646690723821426080755717294816593790357951155810746839509293160046705752336562480964507720333441 * 4627746553768098670176289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P08LogP4 * (q11EdgeS005G033082P08LogY ^ 2)) = N3.frac (62315269852767518600161710778607023067841711052558234731157750569594383812226937674731136892519592275390625) (2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62315269852767518600161710778607023067841711052558234731157750569594383812226937674731136892519592275390625 : Int) * 2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449 = (62315269852767518600161710778607023067841711052558234731157750569594383812226937674731136892519592275390625 : Int) * 2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P08LogP4 * (q11EdgeS005G033082P08LogY ^ 2)) = q11EdgeS005G033082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 4 q11EdgeS005G033082P08LogP4 q11EdgeS005G033082P08LogP5 q11EdgeS005G033082P08LogP4_exact hBridge19
theorem q11EdgeS005G033082P08LogP6_exact : (q11EdgeS005G033082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P08LogP6 := by
  have hBridge1 : q11EdgeS005G033082P08LogP6 = N3.frac (142401110482224312098444143135873490795461586608387935981258572974122323140572697401121911739707615951055912700529938965087890625) (9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761) := by simp only [q11EdgeS005G033082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G033082P08LogP5 = N3.frac (62315269852767518600161710778607023067841711052558234731157750569594383812226937674731136892519592275390625) (2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449) := by simp only [q11EdgeS005G033082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge8 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge10 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge9.trans hBridge8
  have hInt11 : (2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62315269852767518600161710778607023067841711052558234731157750569594383812226937674731136892519592275390625 : Int) * (2285172010306235656225 : Int) * (9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761 : Int) = (142401110482224312098444143135873490795461586608387935981258572974122323140572697401121911739707615951055912700529938965087890625 : Int) * 2122500642394307592758484511497273511111925181327935673216306385903313132142843024325295165462489368558778473090133331980449 * 4627746553768098670176289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G033082P08LogP5 * (q11EdgeS005G033082P08LogY ^ 2)) = N3.frac (142401110482224312098444143135873490795461586608387935981258572974122323140572697401121911739707615951055912700529938965087890625) (9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142401110482224312098444143135873490795461586608387935981258572974122323140572697401121911739707615951055912700529938965087890625 : Int) * 9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761 = (142401110482224312098444143135873490795461586608387935981258572974122323140572697401121911739707615951055912700529938965087890625 : Int) * 9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G033082P08LogP5 * (q11EdgeS005G033082P08LogY ^ 2)) = q11EdgeS005G033082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08LogY ^ 2) 5 q11EdgeS005G033082P08LogP5 q11EdgeS005G033082P08LogP6 q11EdgeS005G033082P08LogP5_exact hBridge19
def q11EdgeS005G033082P08LogPositive : QI := ⟨((356624799157 : Rat) / 549755813888), ((178312399579 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082P08LogPositive_exact : logPos q11EdgeS005G033082P08LogArgument q11EdgeS005G033082P08LogK = q11EdgeS005G033082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G033082P08LogArgument q11EdgeS005G033082P08LogK q11EdgeS005G033082P08LogDown q11EdgeS005G033082P08LogUp q11EdgeS005G033082P08LogY q11EdgeS005G033082P08LogH0 q11EdgeS005G033082P08LogP6 q11EdgeS005G033082P08LogPositive
    q11EdgeS005G033082P08LogDown_exact q11EdgeS005G033082P08LogUp_exact q11EdgeS005G033082P08LogY_exact q11EdgeS005G033082P08LogH0_exact q11EdgeS005G033082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P08LogDown = N3.frac (1051708154991) (1099511627776) := by simp only [q11EdgeS005G033082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P08LogUp = N3.frac (65731759687) (68719476736) := by simp only [q11EdgeS005G033082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P08LogY = N3.frac (-47803472785) (2151219782767) := by simp only [q11EdgeS005G033082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G033082P08LogH0 = N3.frac (1471135124936074210183729684107746603761395532745984545066781888673610677090895153061820158601014236775344955210401410861947132) (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157) := by simp only [q11EdgeS005G033082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P08LogP6 = N3.frac (142401110482224312098444143135873490795461586608387935981258572974122323140572697401121911739707615951055912700529938965087890625) (9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761) := by simp only [q11EdgeS005G033082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1051708154991 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G033082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2151219782767 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-47803472785 : Int) * 1 < (0 : Int) * 2151219782767 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G033082P08LogY) = N3.frac (47803472785) (2151219782767) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-47803472785) (2151219782767))
  have hInt18 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-47803472785 : Int) * (1471135124936074210183729684107746603761395532745984545066781888673610677090895153061820158601014236775344955210401410861947132 : Int) * (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 : Int) = (-70325367907939198371258291804041311780584049983243248518130514022739847750000029420679129374247967741087748725387467793064693116670802620 : Int) * 2151219782767 * 1470892945179255161781629766467610543200564150660259421538900325430996000574990215857429549665505132411233481851462399062451157 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0) = N3.frac (-70325367907939198371258291804041311780584049983243248518130514022739847750000029420679129374247967741087748725387467793064693116670802620) (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-70325367907939198371258291804041311780584049983243248518130514022739847750000029420679129374247967741087748725387467793064693116670802620 : Int) * (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 : Int) = (-140650735815878396742516583608082623561168099966486497036261028045479695500000058841358258748495935482175497450774935586129386233341605240 : Int) * 1 * 3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) = N3.frac (-140650735815878396742516583608082623561168099966486497036261028045479695500000058841358258748495935482175497450774935586129386233341605240) (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21130130509595466948896872895278571026045336426085764762805150521465167459937376781370306602352581226193039016717288024767737657410109559812638559419841103776687 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47803472785 : Int) * (142401110482224312098444143135873490795461586608387935981258572974122323140572697401121911739707615951055912700529938965087890625 : Int) * (21130130509595466948896872895278571026045336426085764762805150521465167459937376781370306602352581226193039016717288024767737657410109559812638559419841103776687 : Int) = (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625 : Int) * 2151219782767 * 9822395033210832550081191252901140035662874923642897077250402703490065147774146311298440998431966344011483635036822135681948223801734857864331373761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) = N3.frac (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625) (21130130509595466948896872895278571026045336426085764762805150521465167459937376781370306602352581226193039016717288024767737657410109559812638559419841103776687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2151219782767 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-47803472785 : Int) * (-47803472785 : Int) * (4627746553768098670176289 : Int) = (2285172010306235656225 : Int) * 2151219782767 * 2151219782767 := by decide +kernel
  have hBridge37 : (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) = N3.frac (2285172010306235656225) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G033082P08LogY ^ 2) = (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogY) := pow_two q11EdgeS005G033082P08LogY
  have hBridge39 : (q11EdgeS005G033082P08LogY ^ 2) = N3.frac (2285172010306235656225) (4627746553768098670176289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4627746553768098670176289 - (2285172010306235656225 : Int) * 1) * (4627746553768098670176289 : Int) = (4625461381757792434520064 : Int) * 1 * 4627746553768098670176289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2)) = N3.frac (4625461381757792434520064) (4627746553768098670176289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21130130509595466948896872895278571026045336426085764762805150521465167459937376781370306602352581226193039016717288024767737657410109559812638559419841103776687 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4627746553768098670176289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (21119696493329963170591947674256472050310369333013174323203717719003630418209243455686226266659436690432661989837323468716259628801791165431931303827500812992512 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4625461381757792434520064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625 : Int) * 4627746553768098670176289 * (21119696493329963170591947674256472050310369333013174323203717719003630418209243455686226266659436690432661989837323468716259628801791165431931303827500812992512 : Int) = (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625 : Int) * 21130130509595466948896872895278571026045336426085764762805150521465167459937376781370306602352581226193039016717288024767737657410109559812638559419841103776687 * (4625461381757792434520064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))) = N3.frac (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625) (21119696493329963170591947674256472050310369333013174323203717719003630418209243455686226266659436690432661989837323468716259628801791165431931303827500812992512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (21119696493329963170591947674256472050310369333013174323203717719003630418209243455686226266659436690432661989837323468716259628801791165431931303827500812992512 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625 : Int) * (10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256 : Int) = (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625 : Int) * 1 * 21119696493329963170591947674256472050310369333013174323203717719003630418209243455686226266659436690432661989837323468716259628801791165431931303827500812992512 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2)))) = N3.frac (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625) (10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G033082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G033082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G033082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((65731759687 : Int) * 1099511627776 - (1051708154991 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G033082P08LogUp - q11EdgeS005G033082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1051708154991 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1051708154991 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1051708154991 : Int) = (1 : Int) * 1099511627776 * (1051708154991 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P08LogUp - q11EdgeS005G033082P08LogDown) / q11EdgeS005G033082P08LogDown) = N3.frac (1) (1051708154991) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-140650735815878396742516583608082623561168099966486497036261028045479695500000058841358258748495935482175497450774935586129386233341605240 : Int) * 10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256 - (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625 : Int) * 3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419) * (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) = (-108429091138693852374182396920812723798048446373936712523041648469044273326323313887736066008628031285422274623046718022871840642917322099630321425365651854406935 : Int) * 3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 * 10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) = N3.frac (-108429091138693852374182396920812723798048446373936712523041648469044273326323313887736066008628031285422274623046718022871840642917322099630321425365651854406935) (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G033082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-108429091138693852374182396920812723798048446373936712523041648469044273326323313887736066008628031285422274623046718022871840642917322099630321425365651854406935 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136) * (1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 : Int) = (754538591834767844648167531431880208659676929146538830078584361096554580669572087291525927946307138793025140230646503623190121873323944976282932930239140573585886676904545750781 : Int) * 2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) + ((q11EdgeS005G033082P08LogK : Rat) * L2.lo)) = N3.frac (754538591834767844648167531431880208659676929146538830078584361096554580669572087291525927946307138793025140230646503623190121873323944976282932930239140573585886676904545750781) (1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-140650735815878396742516583608082623561168099966486497036261028045479695500000058841358258748495935482175497450774935586129386233341605240 : Int) * 10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256 + (6807267609490788129663320837238372974443795956946993150402416463216392983511342669528571536316285022973533214793118792395290044625244140625 : Int) * 3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419) * (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) = (-108429091138693852371037439285227979682143992147132584208848614736934762490837397481730092450245790972100074573268594342258068297682901217543697424748789061438185 : Int) * 3164214002002030129002741026911674093685476481095211132422778238913732822005376259249970034474434588459017261739019979072394842428087811419 * 10559848246664981585295973837128236025155184666506587161601858859501815209104621727843113133329718345216330994918661734358129814400895582715965651913750406496256 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) = N3.frac (-108429091138693852371037439285227979682143992147132584208848614736934762490837397481730092450245790972100074573268594342258068297682901217543697424748789061438185) (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1051708154991 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-108429091138693852371037439285227979682143992147132584208848614736934762490837397481730092450245790972100074573268594342258068297682901217543697424748789061438185 : Int) * 1051708154991 + (1 : Int) * 2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136) * (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) = (-108429091136374458979055530305230380312767037077182365696382508014635719029445191480954432901291604085777268965926053853644766896559651679047234852911209054522089 : Int) * 2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 * 1051708154991 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) + ((q11EdgeS005G033082P08LogUp - q11EdgeS005G033082P08LogDown) / q11EdgeS005G033082P08LogDown)) = N3.frac (-108429091136374458979055530305230380312767037077182365696382508014635719029445191480954432901291604085777268965926053853644766896559651679047234852911209054522089) (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G033082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-108429091136374458979055530305230380312767037077182365696382508014635719029445191480954432901291604085777268965926053853644766896559651679047234852911209054522089 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136) * (1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 : Int) = (754538591835873817604618085116382788459083352359129509890286130025259593911916062264883391983553649689124595487547209488559940659079045837460288963364564805826675167959117066499 : Int) * 2439324944979610746203369956376622521810847657963021634330029396544919313303167619131759133799164937744972459826210860636727987126606879607388065592076343900635136 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) + ((q11EdgeS005G033082P08LogUp - q11EdgeS005G033082P08LogDown) / q11EdgeS005G033082P08LogDown)) + ((q11EdgeS005G033082P08LogK : Rat) * L2.hi)) = N3.frac (754538591835873817604618085116382788459083352359129509890286130025259593911916062264883391983553649689124595487547209488559940659079045837460288963364564805826675167959117066499) (1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (713249598314 : Int) * 1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 ≤ (754538591834767844648167531431880208659676929146538830078584361096554580669572087291525927946307138793025140230646503623190121873323944976282932930239140573585886676904545750781 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (754538591834767844648167531431880208659676929146538830078584361096554580669572087291525927946307138793025140230646503623190121873323944976282932930239140573585886676904545750781 : Int) * 1099511627776 < ((713249598314 : Int)+1) * 1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) + ((q11EdgeS005G033082P08LogK : Rat) * L2.lo))) = N3.frac (713249598314) 1099511627776 := root129_rdn_cert (713249598314 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((713249598316 : Int)-1) * 1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 < (754538591835873817604618085116382788459083352359129509890286130025259593911916062264883391983553649689124595487547209488559940659079045837460288963364564805826675167959117066499 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (754538591835873817604618085116382788459083352359129509890286130025259593911916062264883391983553649689124595487547209488559940659079045837460288963364564805826675167959117066499 : Int) * 1099511627776 ≤ (713249598316 : Int) * 1163160774698071835614857652843772183328079060536871735730185220978221565867980775419120375537474125740514974511247091596950524867347183040327103420293971968000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) + ((q11EdgeS005G033082P08LogUp - q11EdgeS005G033082P08LogDown) / q11EdgeS005G033082P08LogDown)) + ((q11EdgeS005G033082P08LogK : Rat) * L2.hi))) = N3.frac (713249598316) 1099511627776 := root129_rup_cert (713249598316 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G033082P08LogPositive.lo = N3.frac (356624799157) (549755813888) := by simp only [q11EdgeS005G033082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G033082P08LogPositive.hi = N3.frac (178312399579) (274877906944) := by simp only [q11EdgeS005G033082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (713249598314 : Int) * 549755813888 = (356624799157 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) + ((q11EdgeS005G033082P08LogK : Rat) * L2.lo))) = q11EdgeS005G033082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (713249598316 : Int) * 274877906944 = (178312399579 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G033082P08LogY * q11EdgeS005G033082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G033082P08LogY) * q11EdgeS005G033082P08LogP6) / ((1 : Rat) - (q11EdgeS005G033082P08LogY ^ 2))))) + ((q11EdgeS005G033082P08LogUp - q11EdgeS005G033082P08LogDown) / q11EdgeS005G033082P08LogDown)) + ((q11EdgeS005G033082P08LogK : Rat) * L2.hi))) = q11EdgeS005G033082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G033082P08LogValue : QI := ⟨((356624799157 : Rat) / 549755813888), ((178312399579 : Rat) / 274877906944)⟩
theorem q11EdgeS005G033082P08LogValue_exact : logI q11EdgeS005G033082P08LogArgument = q11EdgeS005G033082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G033082P08LogArgument q11EdgeS005G033082P08LogK q11EdgeS005G033082P08LogPositive q11EdgeS005G033082P08LogValue q11EdgeS005G033082P08LogK_exact q11EdgeS005G033082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P08LogArgument = N3.frac (75097847581975666880283842530640840220661264481) (39255641522510491257503812347741638262025000000) := by simp only [q11EdgeS005G033082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (39255641522510491257503812347741638262025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 39255641522510491257503812347741638262025000000 < (75097847581975666880283842530640840220661264481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G033082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P08LogPositive.lo = N3.frac (356624799157) (549755813888) := by simp only [q11EdgeS005G033082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G033082P08LogPositive.hi = N3.frac (178312399579) (274877906944) := by simp only [q11EdgeS005G033082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G033082P08LogValue.lo = N3.frac (356624799157) (549755813888) := by simp only [q11EdgeS005G033082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G033082P08LogValue.hi = N3.frac (178312399579) (274877906944) := by simp only [q11EdgeS005G033082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (356624799157 : Int) * 549755813888 = (356624799157 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G033082P08LogPositive.lo = q11EdgeS005G033082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (178312399579 : Int) * 274877906944 = (178312399579 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G033082P08LogPositive.hi = q11EdgeS005G033082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G033082P08AtanMagnitude : Rat := ((264639137028750518635441 : Rat) / 71161609977950000000000)
def q11EdgeS005G033082P08AtanReduced : Rat := ((71161609977950000000000 : Rat) / 264639137028750518635441)
def q11EdgeS005G033082P08AtanRatio : Rat := ((20007302883049481364559 : Rat) / 1129718158092952074541764)
def q11EdgeS005G033082P08AtanDown : Rat := ((19472345383 : Rat) / 1099511627776)
def q11EdgeS005G033082P08AtanUp : Rat := ((2434043173 : Rat) / 137438953472)
def q11EdgeS005G033082P08AtanIndex : Nat := 1
theorem q11EdgeS005G033082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G033082P08AtanArgument = q11EdgeS005G033082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G033082P08AtanArgument = N3.frac (-264639137028750518635441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-264639137028750518635441 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G033082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G033082P08AtanArgument) = N3.frac (264639137028750518635441) (71161609977950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-264639137028750518635441) (71161609977950000000000))
  have hBridge8 : q11EdgeS005G033082P08AtanMagnitude = N3.frac (264639137028750518635441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (264639137028750518635441 : Int) * 71161609977950000000000 = (264639137028750518635441 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G033082P08AtanArgument) = q11EdgeS005G033082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G033082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G033082P08AtanMagnitude = q11EdgeS005G033082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G033082P08AtanMagnitude = N3.frac (264639137028750518635441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 71161609977950000000000 < (264639137028750518635441 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (71161609977950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 71161609977950000000000 * (264639137028750518635441 : Int) = (71161609977950000000000 : Int) * 1 * (264639137028750518635441 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G033082P08AtanMagnitude) = N3.frac (71161609977950000000000) (264639137028750518635441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G033082P08AtanReduced = N3.frac (71161609977950000000000) (264639137028750518635441) := by simp only [q11EdgeS005G033082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (71161609977950000000000 : Int) * 264639137028750518635441 = (71161609977950000000000 : Int) * 264639137028750518635441 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G033082P08AtanMagnitude) = q11EdgeS005G033082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G033082P08AtanIndex_exact : atIdx q11EdgeS005G033082P08AtanReduced = q11EdgeS005G033082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G033082P08AtanReduced = N3.frac (71161609977950000000000) (264639137028750518635441) := by simp only [q11EdgeS005G033082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (264639137028750518635441 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 264639137028750518635441 ≤ (71161609977950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G033082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (264639137028750518635441 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (71161609977950000000000 : Int) * 8 < (3 : Int) * 264639137028750518635441 := by decide +kernel
  have hBridge25 : q11EdgeS005G033082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G033082P08AtanIndex]
theorem q11EdgeS005G033082P08AtanRatio_exact : (q11EdgeS005G033082P08AtanReduced - (q11EdgeS005G033082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G033082P08AtanReduced * ((q11EdgeS005G033082P08AtanIndex : Rat) / 4)) = q11EdgeS005G033082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G033082P08AtanReduced = N3.frac (71161609977950000000000) (264639137028750518635441) := by simp only [q11EdgeS005G033082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G033082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G033082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G033082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G033082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1058556548115002074541764 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((71161609977950000000000 : Int) * 4 - (1 : Int) * 264639137028750518635441) * (1058556548115002074541764 : Int) = (20007302883049481364559 : Int) * 264639137028750518635441 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G033082P08AtanReduced - ((q11EdgeS005G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (20007302883049481364559) (1058556548115002074541764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71161609977950000000000 : Int) * (1 : Int) * (264639137028750518635441 : Int) = (17790402494487500000000 : Int) * 264639137028750518635441 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G033082P08AtanReduced * ((q11EdgeS005G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (17790402494487500000000) (264639137028750518635441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 264639137028750518635441 + (17790402494487500000000 : Int) * 1) * (264639137028750518635441 : Int) = (282429539523238018635441 : Int) * 1 * 264639137028750518635441 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G033082P08AtanReduced * ((q11EdgeS005G033082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (282429539523238018635441) (264639137028750518635441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1058556548115002074541764 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (264639137028750518635441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1129718158092952074541764 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (282429539523238018635441 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (20007302883049481364559 : Int) * 264639137028750518635441 * (1129718158092952074541764 : Int) = (20007302883049481364559 : Int) * 1058556548115002074541764 * (282429539523238018635441 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G033082P08AtanReduced - ((q11EdgeS005G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P08AtanReduced * ((q11EdgeS005G033082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20007302883049481364559) (1129718158092952074541764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G033082P08AtanRatio = N3.frac (20007302883049481364559) (1129718158092952074541764) := by simp only [q11EdgeS005G033082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1129718158092952074541764 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1129718158092952074541764 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (20007302883049481364559 : Int) * 1129718158092952074541764 = (20007302883049481364559 : Int) * 1129718158092952074541764 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G033082P08AtanReduced - ((q11EdgeS005G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G033082P08AtanReduced * ((q11EdgeS005G033082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G033082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G033082P08AtanDown_exact : rdn q11EdgeS005G033082P08AtanRatio = q11EdgeS005G033082P08AtanDown := by
  have hBridge1 : q11EdgeS005G033082P08AtanRatio = N3.frac (20007302883049481364559) (1129718158092952074541764) := by simp only [q11EdgeS005G033082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1129718158092952074541764 : Nat) := by decide +kernel
  have hInt3 : (19472345383 : Int) * 1129718158092952074541764 ≤ (20007302883049481364559 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (20007302883049481364559 : Int) * 1099511627776 < ((19472345383 : Int)+1) * 1129718158092952074541764 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G033082P08AtanRatio) = N3.frac (19472345383) 1099511627776 := root129_rdn_cert (19472345383 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19472345383 : Int) * 1099511627776 = (19472345383 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G033082P08AtanRatio) = q11EdgeS005G033082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G033082P08AtanUp_exact : rup q11EdgeS005G033082P08AtanRatio = q11EdgeS005G033082P08AtanUp := by
  have hBridge1 : q11EdgeS005G033082P08AtanRatio = N3.frac (20007302883049481364559) (1129718158092952074541764) := by simp only [q11EdgeS005G033082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1129718158092952074541764 : Nat) := by decide +kernel
  have hInt3 : ((19472345384 : Int)-1) * 1129718158092952074541764 < (20007302883049481364559 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (20007302883049481364559 : Int) * 1099511627776 ≤ (19472345384 : Int) * 1129718158092952074541764 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G033082P08AtanRatio) = N3.frac (19472345384) 1099511627776 := root129_rup_cert (19472345384 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G033082P08AtanUp = N3.frac (2434043173) (137438953472) := by simp only [q11EdgeS005G033082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19472345384 : Int) * 137438953472 = (2434043173 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G033082P08AtanRatio) = q11EdgeS005G033082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G033082P08AtanH0 : Rat := ((8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G033082P08AtanH1 : Rat := ((2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G033082P08AtanH2 : Rat := ((1224150773174058734750335250128460648233571983726962002231153291951503897813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G033082P08AtanH3 : Rat := ((144653375038312817590833439289750396894177419898719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G033082P08AtanH4 : Rat := ((13294771465648487349017735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G033082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G033082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G033082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G033082P08AtanP1 : Rat := ((379172234714841416689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G033082P08AtanP2 : Rat := ((143771583578646790354384277465936527722721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G033082P08AtanP3 : Rat := ((54514192634007100680582378247705849384884780546177402613890769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G033082P08AtanP4 : Rat := ((20670268244711819429070025110608595626293194810736921658090723981739954982259643841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G033082P08AtanP5 : Rat := ((7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G033082P08AtanP6 : Rat := ((2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G033082P08AtanH6_exact : hsum (-q11EdgeS005G033082P08AtanDown ^ 2) 6 0 = q11EdgeS005G033082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge8 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (-379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G033082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G033082P08AtanH5_exact : hsum (-q11EdgeS005G033082P08AtanDown ^ 2) 5 1 = q11EdgeS005G033082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge8 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (-379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G033082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-379172234714841416689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH6)) = q11EdgeS005G033082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P08AtanDown ^ 2) 5 0 q11EdgeS005G033082P08AtanH6 q11EdgeS005G033082P08AtanH5 q11EdgeS005G033082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5296bfb3465636d8 : q11EdgeS005G033082P08AtanH4 = N3.frac (13294771465648487349017735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanH4_exact : hsum (-q11EdgeS005G033082P08AtanDown ^ 2) 4 2 = q11EdgeS005G033082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge8 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (-379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P08AtanH4 = N3.frac (13294771465648487349017735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5296bfb3465636d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G033082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-379172234714841416689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-379172234714841416689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH5) = N3.frac (-379172234714841416689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-379172234714841416689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294771465648487349017735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH5)) = N3.frac (13294771465648487349017735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294771465648487349017735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294771465648487349017735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH5)) = q11EdgeS005G033082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P08AtanDown ^ 2) 4 1 q11EdgeS005G033082P08AtanH5 q11EdgeS005G033082P08AtanH4 q11EdgeS005G033082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ff76e2901993fbd1 : q11EdgeS005G033082P08AtanH3 = N3.frac (144653375038312817590833439289750396894177419898719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanH3_exact : hsum (-q11EdgeS005G033082P08AtanDown ^ 2) 3 3 = q11EdgeS005G033082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge8 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (-379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P08AtanH3 = N3.frac (144653375038312817590833439289750396894177419898719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff76e2901993fbd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P08AtanH4 = N3.frac (13294771465648487349017735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5296bfb3465636d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-379172234714841416689 : Int) * (13294771465648487349017735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5041008206653044475908449880231721679985979415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH4) = N3.frac (-5041008206653044475908449880231721679985979415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5041008206653044475908449880231721679985979415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144653375038312817590833439289750396894177419898719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH4)) = N3.frac (144653375038312817590833439289750396894177419898719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144653375038312817590833439289750396894177419898719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144653375038312817590833439289750396894177419898719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH4)) = q11EdgeS005G033082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P08AtanDown ^ 2) 3 2 q11EdgeS005G033082P08AtanH4 q11EdgeS005G033082P08AtanH3 q11EdgeS005G033082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_861ad698b01cdd36 : q11EdgeS005G033082P08AtanH2 = N3.frac (1224150773174058734750335250128460648233571983726962002231153291951503897813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanH2_exact : hsum (-q11EdgeS005G033082P08AtanDown ^ 2) 2 4 = q11EdgeS005G033082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge8 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (-379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P08AtanH2 = N3.frac (1224150773174058734750335250128460648233571983726962002231153291951503897813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_861ad698b01cdd36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P08AtanH3 = N3.frac (144653375038312817590833439289750396894177419898719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ff76e2901993fbd1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-379172234714841416689 : Int) * (144653375038312817590833439289750396894177419898719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-54848543472321130177983577276376646974871361568387149423961108856321391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH3) = N3.frac (-54848543472321130177983577276376646974871361568387149423961108856321391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-54848543472321130177983577276376646974871361568387149423961108856321391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224150773174058734750335250128460648233571983726962002231153291951503897813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH3)) = N3.frac (1224150773174058734750335250128460648233571983726962002231153291951503897813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224150773174058734750335250128460648233571983726962002231153291951503897813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224150773174058734750335250128460648233571983726962002231153291951503897813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH3)) = q11EdgeS005G033082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P08AtanDown ^ 2) 2 3 q11EdgeS005G033082P08AtanH3 q11EdgeS005G033082P08AtanH2 q11EdgeS005G033082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e3ae4108f40819c : q11EdgeS005G033082P08AtanH1 = N3.frac (2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanH1_exact : hsum (-q11EdgeS005G033082P08AtanDown ^ 2) 1 5 = q11EdgeS005G033082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge8 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (-379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P08AtanH1 = N3.frac (2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e3ae4108f40819c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P08AtanH2 = N3.frac (1224150773174058734750335250128460648233571983726962002231153291951503897813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_861ad698b01cdd36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-379172234714841416689 : Int) * (1224150773174058734750335250128460648233571983726962002231153291951503897813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-464163984292308794239176892173181735891335621891637710637340949946695550662401992038750408801157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH2) = N3.frac (-464163984292308794239176892173181735891335621891637710637340949946695550662401992038750408801157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-464163984292308794239176892173181735891335621891637710637340949946695550662401992038750408801157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH2)) = N3.frac (2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH2)) = q11EdgeS005G033082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P08AtanDown ^ 2) 1 4 q11EdgeS005G033082P08AtanH2 q11EdgeS005G033082P08AtanH1 q11EdgeS005G033082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f82a3b530bf80d21 : q11EdgeS005G033082P08AtanH0 = N3.frac (8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanH0_exact : hsum (-q11EdgeS005G033082P08AtanDown ^ 2) 0 6 = q11EdgeS005G033082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge8 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (-379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G033082P08AtanH0 = N3.frac (8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f82a3b530bf80d21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G033082P08AtanH1 = N3.frac (2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e3ae4108f40819c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-379172234714841416689 : Int) * (2466600862504358836372010893733659510630232387700042311578195716084717087725977433284482460002944123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-935266561185333029683740996679112085945322159606652940432417879750871684499542830543867173729455393763757137996226668747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH1) = N3.frac (-935266561185333029683740996679112085945322159606652940432417879750871684499542830543867173729455393763757137996226668747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-935266561185333029683740996679112085945322159606652940432417879750871684499542830543867173729455393763757137996226668747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH1)) = N3.frac (8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G033082P08AtanDown ^ 2)) * q11EdgeS005G033082P08AtanH1)) = q11EdgeS005G033082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G033082P08AtanDown ^ 2) 0 5 q11EdgeS005G033082P08AtanH1 q11EdgeS005G033082P08AtanH0 q11EdgeS005G033082P08AtanH1_exact hBridge33
theorem q11EdgeS005G033082P08AtanP0_exact : (q11EdgeS005G033082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G033082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G033082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G033082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6844abdbacd1db45 : q11EdgeS005G033082P08AtanP1 = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanP1_exact : (q11EdgeS005G033082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G033082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G033082P08AtanP1 = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6844abdbacd1db45
  have hBridge2 : q11EdgeS005G033082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G033082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge10 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (379172234714841416689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P08AtanP0 * (q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379172234714841416689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (379172234714841416689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P08AtanP0 * (q11EdgeS005G033082P08AtanDown ^ 2)) = q11EdgeS005G033082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08AtanDown ^ 2) 0 q11EdgeS005G033082P08AtanP0 q11EdgeS005G033082P08AtanP1 q11EdgeS005G033082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0133e246448902f9 : q11EdgeS005G033082P08AtanP2 = N3.frac (143771583578646790354384277465936527722721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanP2_exact : (q11EdgeS005G033082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G033082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G033082P08AtanP2 = N3.frac (143771583578646790354384277465936527722721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0133e246448902f9
  have hBridge2 : q11EdgeS005G033082P08AtanP1 = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6844abdbacd1db45
  have hBridge3 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge10 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379172234714841416689 : Int) * (379172234714841416689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (143771583578646790354384277465936527722721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P08AtanP1 * (q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (143771583578646790354384277465936527722721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143771583578646790354384277465936527722721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (143771583578646790354384277465936527722721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P08AtanP1 * (q11EdgeS005G033082P08AtanDown ^ 2)) = q11EdgeS005G033082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08AtanDown ^ 2) 1 q11EdgeS005G033082P08AtanP1 q11EdgeS005G033082P08AtanP2 q11EdgeS005G033082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e8984479768cdc6e : q11EdgeS005G033082P08AtanP3 = N3.frac (54514192634007100680582378247705849384884780546177402613890769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanP3_exact : (q11EdgeS005G033082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G033082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G033082P08AtanP3 = N3.frac (54514192634007100680582378247705849384884780546177402613890769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8984479768cdc6e
  have hBridge2 : q11EdgeS005G033082P08AtanP2 = N3.frac (143771583578646790354384277465936527722721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0133e246448902f9
  have hBridge3 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge10 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143771583578646790354384277465936527722721 : Int) * (379172234714841416689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (54514192634007100680582378247705849384884780546177402613890769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P08AtanP2 * (q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (54514192634007100680582378247705849384884780546177402613890769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54514192634007100680582378247705849384884780546177402613890769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (54514192634007100680582378247705849384884780546177402613890769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P08AtanP2 * (q11EdgeS005G033082P08AtanDown ^ 2)) = q11EdgeS005G033082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08AtanDown ^ 2) 2 q11EdgeS005G033082P08AtanP2 q11EdgeS005G033082P08AtanP3 q11EdgeS005G033082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d29338ee8c98b01 : q11EdgeS005G033082P08AtanP4 = N3.frac (20670268244711819429070025110608595626293194810736921658090723981739954982259643841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanP4_exact : (q11EdgeS005G033082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G033082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G033082P08AtanP4 = N3.frac (20670268244711819429070025110608595626293194810736921658090723981739954982259643841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d29338ee8c98b01
  have hBridge2 : q11EdgeS005G033082P08AtanP3 = N3.frac (54514192634007100680582378247705849384884780546177402613890769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e8984479768cdc6e
  have hBridge3 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge10 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54514192634007100680582378247705849384884780546177402613890769 : Int) * (379172234714841416689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20670268244711819429070025110608595626293194810736921658090723981739954982259643841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P08AtanP3 * (q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (20670268244711819429070025110608595626293194810736921658090723981739954982259643841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20670268244711819429070025110608595626293194810736921658090723981739954982259643841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20670268244711819429070025110608595626293194810736921658090723981739954982259643841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P08AtanP3 * (q11EdgeS005G033082P08AtanDown ^ 2)) = q11EdgeS005G033082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08AtanDown ^ 2) 3 q11EdgeS005G033082P08AtanP3 q11EdgeS005G033082P08AtanP4 q11EdgeS005G033082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_14fd9f90bd588c5a : q11EdgeS005G033082P08AtanP5 = N3.frac (7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanP5_exact : (q11EdgeS005G033082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G033082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G033082P08AtanP5 = N3.frac (7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14fd9f90bd588c5a
  have hBridge2 : q11EdgeS005G033082P08AtanP4 = N3.frac (20670268244711819429070025110608595626293194810736921658090723981739954982259643841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d29338ee8c98b01
  have hBridge3 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge10 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20670268244711819429070025110608595626293194810736921658090723981739954982259643841 : Int) * (379172234714841416689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P08AtanP4 * (q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P08AtanP4 * (q11EdgeS005G033082P08AtanDown ^ 2)) = q11EdgeS005G033082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08AtanDown ^ 2) 4 q11EdgeS005G033082P08AtanP4 q11EdgeS005G033082P08AtanP5 q11EdgeS005G033082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_755557236e5d1d9a : q11EdgeS005G033082P08AtanP6 = N3.frac (2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanP6_exact : (q11EdgeS005G033082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G033082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G033082P08AtanP6 = N3.frac (2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_755557236e5d1d9a
  have hBridge2 : q11EdgeS005G033082P08AtanP5 = N3.frac (7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14fd9f90bd588c5a
  have hBridge3 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19472345383 : Int) * (19472345383 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (379172234714841416689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G033082P08AtanDown ^ 2) = (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanDown) := pow_two q11EdgeS005G033082P08AtanDown
  have hBridge10 : (q11EdgeS005G033082P08AtanDown ^ 2) = N3.frac (379172234714841416689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7837591802502603094516532296844730203076472235864482367568288292982093947679475909949878459733013462449 : Int) * (379172234714841416689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G033082P08AtanP5 * (q11EdgeS005G033082P08AtanDown ^ 2)) = N3.frac (2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G033082P08AtanP5 * (q11EdgeS005G033082P08AtanDown ^ 2)) = q11EdgeS005G033082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G033082P08AtanDown ^ 2) 5 q11EdgeS005G033082P08AtanP5 q11EdgeS005G033082P08AtanP6 q11EdgeS005G033082P08AtanP5_exact hBridge19
def q11EdgeS005G033082P08AtanSeries : QI := ⟨((2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977 : Rat) / (45045 * 2 ^ 520)), ((2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G033082P08AtanShifted : QI := ⟨((3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G033082P08AtanPositive : QI := ⟨((19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G033082P08AtanValue : QI := ⟨((-1438281627543 : Rat) / 1099511627776), ((-1438281627541 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_12514881cd1ade4f : q11EdgeS005G033082P08AtanSeries.lo = N3.frac (2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33f5e9b642929eac : q11EdgeS005G033082P08AtanSeries.hi = N3.frac (2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanSeries_exact : atser q11EdgeS005G033082P08AtanRatio = q11EdgeS005G033082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G033082P08AtanRatio q11EdgeS005G033082P08AtanDown q11EdgeS005G033082P08AtanUp q11EdgeS005G033082P08AtanH0 q11EdgeS005G033082P08AtanP6 q11EdgeS005G033082P08AtanSeries
    q11EdgeS005G033082P08AtanDown_exact q11EdgeS005G033082P08AtanUp_exact q11EdgeS005G033082P08AtanH0_exact q11EdgeS005G033082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P08AtanDown = N3.frac (19472345383) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082P08AtanUp = N3.frac (2434043173) (137438953472) := by simp only [q11EdgeS005G033082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G033082P08AtanH0 = N3.frac (8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f82a3b530bf80d21
  have hBridge7 : q11EdgeS005G033082P08AtanP6 = N3.frac (2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_755557236e5d1d9a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19472345383 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G033082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19472345383 : Int) * (8946560561009952930128076189993757032466485249993652819017802252533593138603855196561177281941948130531640733747573837879093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (174210517233912046756026765996897165549972545159951506249706236286929512404893258802758597923066782953583275777204301709476547090777619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanH0) = N3.frac (174210517233912046756026765996897165549972545159951506249706236286929512404893258802758597923066782953583275777204301709476547090777619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19472345383 : Int) * (2971797198537634033694200592622240816835889673542882779854218949856243115445599530793767447163064267247775025266152263411361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (57867861458156632427748933343623554832828484953310130750804505781304324142772656011118983874941390932474490130264068372613215198096263 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanP6) = N3.frac (57867861458156632427748933343623554832828484953310130750804505781304324142772656011118983874941390932474490130264068372613215198096263) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (57867861458156632427748933343623554832828484953310130750804505781304324142772656011118983874941390932474490130264068372613215198096263 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (57867861458156632427748933343623554832828484953310130750804505781304324142772656011118983874941390932474490130264068372613215198096263 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanP6) / (13 : Rat)) = N3.frac (57867861458156632427748933343623554832828484953310130750804505781304324142772656011118983874941390932474490130264068372613215198096263) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((174210517233912046756026765996897165549972545159951506249706236286929512404893258802758597923066782953583275777204301709476547090777619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (57867861458156632427748933343623554832828484953310130750804505781304324142772656011118983874941390932474490130264068372613215198096263 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanH0) - ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanP6) / (13 : Rat))) = N3.frac (2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((174210517233912046756026765996897165549972545159951506249706236286929512404893258802758597923066782953583275777204301709476547090777619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (57867861458156632427748933343623554832828484953310130750804505781304324142772656011118983874941390932474490130264068372613215198096263 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2737898700322442827704648238591571252983116965743245385768051598287379412912681926370096309763705854298148839783432217039887323371846550122680392117099267925567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanH0) + ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanP6) / (13 : Rat))) = N3.frac (2737898700322442827704648238591571252983116965743245385768051598287379412912681926370096309763705854298148839783432217039887323371846550122680392117099267925567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2434043173 : Int) * 1099511627776 - (19472345383 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G033082P08AtanUp - q11EdgeS005G033082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2737898700322442827704648238591571252983116965743245385768051598287379412912681926370096309763705854298148839783432217039887323371846550122680392117099267925567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanH0) + ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P08AtanUp - q11EdgeS005G033082P08AtanDown)) = N3.frac (2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G033082P08AtanSeries.lo = N3.frac (2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12514881cd1ade4f
  have hBridge52 : q11EdgeS005G033082P08AtanSeries.hi = N3.frac (2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33f5e9b642929eac
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanH0) - ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanP6) / (13 : Rat))) = q11EdgeS005G033082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanH0) + ((q11EdgeS005G033082P08AtanDown * q11EdgeS005G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G033082P08AtanUp - q11EdgeS005G033082P08AtanDown)) = q11EdgeS005G033082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c7b21553250dc514 : q11EdgeS005G033082P08AtanShifted.lo = N3.frac (3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d712b484cf288475 : q11EdgeS005G033082P08AtanShifted.hi = N3.frac (3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanShifted_exact : atanS q11EdgeS005G033082P08AtanReduced = q11EdgeS005G033082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G033082P08AtanReduced q11EdgeS005G033082P08AtanRatio q11EdgeS005G033082P08AtanIndex q11EdgeS005G033082P08AtanSeries q11EdgeS005G033082P08AtanShifted
    q11EdgeS005G033082P08AtanIndex_exact q11EdgeS005G033082P08AtanRatio_exact q11EdgeS005G033082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G033082P08AtanSeries.lo = N3.frac (2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12514881cd1ade4f
  have hBridge9 : q11EdgeS005G033082P08AtanSeries.hi = N3.frac (2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33f5e9b642929eac
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2737898700322442827704247214311666227520392665635174074533060096886652973706578851145031870797396439791991785225178873200725275155243820128858182535776460822977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G033082P08AtanSeries.lo) = N3.frac (3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2737898700463061991153632108654155300199150141985690989104395223777830138159006796345232652122025042710643835624326621152251084700172004187153932928721108903487 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G033082P08AtanSeries.hi) = N3.frac (3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G033082P08AtanShifted.lo = N3.frac (3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7b21553250dc514
  have hBridge21 : q11EdgeS005G033082P08AtanShifted.hi = N3.frac (3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d712b484cf288475
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G033082P08AtanSeries.lo) = q11EdgeS005G033082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G033082P08AtanSeries.hi) = q11EdgeS005G033082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G033082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d9469bed749b6a9e : q11EdgeS005G033082P08AtanPositive.lo = N3.frac (19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6c16057d46f34c5 : q11EdgeS005G033082P08AtanPositive.hi = N3.frac (19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G033082P08AtanPositive_exact : atanP q11EdgeS005G033082P08AtanMagnitude = q11EdgeS005G033082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G033082P08AtanMagnitude q11EdgeS005G033082P08AtanReduced q11EdgeS005G033082P08AtanShifted q11EdgeS005G033082P08AtanPositive
    q11EdgeS005G033082P08AtanReduced_exact q11EdgeS005G033082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P08AtanMagnitude = N3.frac (264639137028750518635441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 71161609977950000000000 < (264639137028750518635441 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G033082P08AtanShifted.lo = N3.frac (3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7b21553250dc514
  have hBridge24 : q11EdgeS005G033082P08AtanShifted.hi = N3.frac (3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d712b484cf288475
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3873313813567867062681431034102463676670894033024387493278464536622178256797505541933296873483474441266654272423381868221327479069646378686672915074698098429079450493670816783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P08AtanShifted.hi) = N3.frac (19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3873313813554456574194319970627515519618842756069246590564380212740444137704697624174430222518663495776149745387407082571028585914399888274096438944938130214944528742231409649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P08AtanShifted.lo) = N3.frac (19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G033082P08AtanPositive.lo = N3.frac (19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9469bed749b6a9e
  have hBridge46 : q11EdgeS005G033082P08AtanPositive.hi = N3.frac (19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6c16057d46f34c5
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G033082P08AtanShifted.hi) = q11EdgeS005G033082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G033082P08AtanShifted.lo) = q11EdgeS005G033082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G033082P08AtanValue_exact : atanI q11EdgeS005G033082P08AtanArgument = q11EdgeS005G033082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G033082P08AtanArgument q11EdgeS005G033082P08AtanMagnitude q11EdgeS005G033082P08AtanPositive q11EdgeS005G033082P08AtanValue
    q11EdgeS005G033082P08AtanMagnitude_exact q11EdgeS005G033082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P08AtanArgument = N3.frac (-264639137028750518635441) (71161609977950000000000) := by simp only [q11EdgeS005G033082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (71161609977950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-264639137028750518635441 : Int) * 1 < (0 : Int) * 71161609977950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G033082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G033082P08AtanPositive.lo = N3.frac (19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9469bed749b6a9e
  have hBridge10 : q11EdgeS005G033082P08AtanPositive.hi = N3.frac (19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6c16057d46f34c5
  have hBridge11 : (-q11EdgeS005G033082P08AtanPositive.hi) = N3.frac (-19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1438281627543 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14102944692110017427825562747522925605176950157784066713824060501514138205279880425612840110365211121777321493842151029358246138403748720293524052889810188386682871556555669504 rfl
  have hInt14 : (-19288059164906040355852373597204223792577962122809479569229201434414177943201141458272120898610748138372885531264856188218631474888595178832312428694231517693583982752546323471 : Int) * 1099511627776 < ((-1438281627543 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 642043301158153625648850241836994775982913938616918630403425466074896480624976106858850020516824154108847574810443310502772993707192032715194299636534003613317128443444330495 rfl
  have hBridge15 : (rdn (-q11EdgeS005G033082P08AtanPositive.hi)) = N3.frac (-1438281627543) 1099511627776 := root129_rdn_cert (-1438281627543 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G033082P08AtanPositive.lo) = N3.frac (-19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1438281627541 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14102944805638068121469169341155481140269478069098195319690380626505191496247722680920941999257890200932694970569654371348179842665913596591093239445528969527042802835100008447 rfl
  have hInt19 : (-19288059164892629867291537593762934780258538780907539064609317790050438897387196110675309074216412910220022553574471226188901736390085716720430856903916845714405469238475195377 : Int) * 1099511627776 ≤ (-1438281627541 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 642043187630102932005243648204439240890386027302790024537105341083843189657133851550748131624145074953474098082939968512839289445027156417625113080815222472957197164899991552 rfl
  have hBridge20 : (rup (-q11EdgeS005G033082P08AtanPositive.lo)) = N3.frac (-1438281627541) 1099511627776 := root129_rup_cert (-1438281627541 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G033082P08AtanValue.lo = N3.frac (-1438281627543) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G033082P08AtanValue.hi = N3.frac (-1438281627541) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1438281627543 : Int) * 1099511627776 = (-1438281627543 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G033082P08AtanPositive.hi)) = q11EdgeS005G033082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1438281627541 : Int) * 1099511627776 = (-1438281627541 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G033082P08AtanPositive.lo)) = q11EdgeS005G033082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G033082P08 : EV := ⟨⟨((237839598773 : Rat) / 549755813888), ((475679197549 : Rat) / 1099511627776)⟩, ⟨((356624799157 : Rat) / 1099511627776), ((178312399579 : Rat) / 549755813888)⟩, ⟨((-1438281627543 : Rat) / 1099511627776), ((-1438281627541 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G033082P08AtU_exact : edge q11EdgeS005G033082P08U q11EdgeS005G033082Y = q11EdgeS005G033082P08 := by
  refine q11Edge082_exact q11EdgeS005G033082P08U q11EdgeS005G033082Y q11EdgeS005G033082P08LogArgument q11EdgeS005G033082P08AtanArgument q11EdgeS005G033082P08LogValue q11EdgeS005G033082P08AtanValue q11EdgeS005G033082P08
    q11EdgeS005G033082P08LogArgument_exact q11EdgeS005G033082P08AtanArgument_exact q11EdgeS005G033082P08LogValue_exact q11EdgeS005G033082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G033082P08U = N3.frac (-264639137028750518635441) (198130364968397742205000) := by simp only [q11EdgeS005G033082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G033082Y = N3.frac (14232321995590000000) (39626072993679548441) := by simp only [q11EdgeS005G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (198130364968397742205000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-264639137028750518635441 : Int) * 1 < (0 : Int) * 198130364968397742205000 := by decide +kernel
  have hBridge19 : q11EdgeS005G033082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (39626072993679548441 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 39626072993679548441 ≤ (14232321995590000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G033082P08LogValue.lo = N3.frac (356624799157) (549755813888) := by simp only [q11EdgeS005G033082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G033082P08LogValue.hi = N3.frac (178312399579) (274877906944) := by simp only [q11EdgeS005G033082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (356624799157 : Int) * (1099511627776 : Int) = (356624799157 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.lo) = N3.frac (356624799157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (178312399579 : Int) * (549755813888 : Int) = (178312399579 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.hi) = N3.frac (178312399579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G033082P08AtanValue.lo = N3.frac (-1438281627543) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G033082P08AtanValue.hi = N3.frac (-1438281627541) (1099511627776) := by simp only [q11EdgeS005G033082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((178312399579 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-371443414309 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.hi) - (1 : Rat)) = N3.frac (-371443414309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-264639137028750518635441 : Int) * (-371443414309 : Int) * (108923320049127984165211382743040000 : Int) = (98298464617746402138102736693925269 : Int) * 198130364968397742205000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.hi) - (1 : Rat))) = N3.frac (98298464617746402138102736693925269) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (14232321995590000000 : Int) * (-1438281627543 : Int) * (340385375153524950516285571072 : Int) = (-159922556590103303660432578125 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G033082Y * q11EdgeS005G033082P08AtanValue.lo) = N3.frac (-159922556590103303660432578125) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (108923320049127984165211382743040000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((98298464617746402138102736693925269 : Int) * 340385375153524950516285571072 + (-159922556590103303660432578125 : Int) * 108923320049127984165211382743040000) * (108923320049127984165211382743040000 : Int) = (47123246508913344966764311693925269 : Int) * 108923320049127984165211382743040000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P08AtanValue.lo)) = N3.frac (47123246508913344966764311693925269) (108923320049127984165211382743040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((356624799157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-742886828619 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.lo) - (1 : Rat)) = N3.frac (-742886828619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (198130364968397742205000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1289033373362461351067590328320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-264639137028750518635441 : Int) * (-742886828619 : Int) * (1289033373362461351067590328320000 : Int) = (1163295439264836943273575289387491 : Int) * 198130364968397742205000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.lo) - (1 : Rat))) = N3.frac (1163295439264836943273575289387491) (1289033373362461351067590328320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (39626072993679548441 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (14232321995590000000 : Int) * (-1438281627541 : Int) * (340385375153524950516285571072 : Int) = (-159922556589880923629251484375 : Int) * 39626072993679548441 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G033082Y * q11EdgeS005G033082P08AtanValue.hi) = N3.frac (-159922556589880923629251484375) (340385375153524950516285571072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1289033373362461351067590328320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (340385375153524950516285571072 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (217846640098255968330422765486080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1163295439264836943273575289387491 : Int) * 340385375153524950516285571072 + (-159922556589880923629251484375 : Int) * 1289033373362461351067590328320000) * (217846640098255968330422765486080000 : Int) = (94246493018233652290513273906485979 : Int) * 1289033373362461351067590328320000 * 340385375153524950516285571072 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P08AtanValue.hi)) = N3.frac (94246493018233652290513273906485979) (217846640098255968330422765486080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (108923320049127984165211382743040000 : Nat) := by decide +kernel
  have hInt79 : (475679197546 : Int) * 108923320049127984165211382743040000 ≤ (47123246508913344966764311693925269 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (47123246508913344966764311693925269 : Int) * 1099511627776 < ((475679197546 : Int)+1) * 108923320049127984165211382743040000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P08AtanValue.lo))) = N3.frac (475679197546) 1099511627776 := root129_rdn_cert (475679197546 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (217846640098255968330422765486080000 : Nat) := by decide +kernel
  have hInt83 : ((475679197549 : Int)-1) * 217846640098255968330422765486080000 < (94246493018233652290513273906485979 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (94246493018233652290513273906485979 : Int) * 1099511627776 ≤ (475679197549 : Int) * 217846640098255968330422765486080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P08AtanValue.hi))) = N3.frac (475679197549) 1099511627776 := root129_rup_cert (475679197549 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G033082P08.g.lo = N3.frac (237839598773) (549755813888) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (475679197546 : Int) * 549755813888 = (237839598773 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P08AtanValue.lo))) = q11EdgeS005G033082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G033082P08.g.hi = N3.frac (475679197549) (1099511627776) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (475679197549 : Int) * 1099511627776 = (475679197549 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G033082Y * q11EdgeS005G033082P08AtanValue.hi))) = q11EdgeS005G033082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G033082P08.l.lo = N3.frac (356624799157) (1099511627776) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (356624799157 : Int) * 1099511627776 = (356624799157 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.lo) = q11EdgeS005G033082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G033082P08.l.hi = N3.frac (178312399579) (549755813888) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (178312399579 : Int) * 549755813888 = (178312399579 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G033082P08LogValue.hi) = q11EdgeS005G033082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G033082P08.a.lo = N3.frac (-1438281627543) (1099511627776) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1438281627543 : Int) * 1099511627776 = (-1438281627543 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G033082P08AtanValue.lo = q11EdgeS005G033082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G033082P08.a.hi = N3.frac (-1438281627541) (1099511627776) := by simp only [q11EdgeS005G033082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1438281627541 : Int) * 1099511627776 = (-1438281627541 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G033082P08AtanValue.hi = q11EdgeS005G033082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G033082P08_exact : edge (q11EdgeS005G033082X - pinnedEdge 8) q11EdgeS005G033082Y = q11EdgeS005G033082P08 := by
  rw [q11EdgeS005G033082P08U_exact]
  exact q11EdgeS005G033082P08AtU_exact

end Li2Lean.P0.Q11Data
end
