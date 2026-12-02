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

def q11EdgeS005G016082F00U : Rat := ((186643769059793702229 : Rat) / 168135417552297605000)
def q11EdgeS005G016082F00LogArgument : Rat := ((65811593688145798415568809028250319568441 : Rat) / 28269518635485465554585214488736025000000)
def q11EdgeS005G016082F00AtanArgument : Rat := ((62214589686597900743 : Rat) / 58666379885000000000)
theorem q11EdgeS005G016082F00U_exact : q11EdgeS005G016082X + frequencyEdge 0 = q11EdgeS005G016082F00U := by
  have hBridge1 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((102576060283644899729 : Int) * 2 + (1 : Int) * 168135417552297605000) * (168135417552297605000 : Int) = (186643769059793702229 : Int) * 168135417552297605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082X + frequencyEdge 0) = N3.frac (186643769059793702229) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082F00U = N3.frac (186643769059793702229) (168135417552297605000) := by simp only [q11EdgeS005G016082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (186643769059793702229 : Int) * 168135417552297605000 = (186643769059793702229 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G016082X + frequencyEdge 0) = q11EdgeS005G016082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G016082F00LogArgument_exact : q11EdgeS005G016082F00U ^ 2 + q11EdgeS005G016082Y ^ 2 = q11EdgeS005G016082F00LogArgument := by
  have hBridge1 : q11EdgeS005G016082F00U = N3.frac (186643769059793702229) (168135417552297605000) := by simp only [q11EdgeS005G016082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (186643769059793702229 : Int) * (186643769059793702229 : Int) * (28269518635485465554585214488736025000000 : Int) = (34835896528845604896543809028250319568441 : Int) * 168135417552297605000 * 168135417552297605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F00U * q11EdgeS005G016082F00U) = N3.frac (34835896528845604896543809028250319568441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00U ^ 2) = (q11EdgeS005G016082F00U * q11EdgeS005G016082F00U) := pow_two q11EdgeS005G016082F00U
  have hBridge8 : (q11EdgeS005G016082F00U ^ 2) = N3.frac (34835896528845604896543809028250319568441) (28269518635485465554585214488736025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35199827931000000 : Int) * (35199827931000000 : Int) * (1130780745419418622183408579549441 : Int) = (1239027886372007740761000000000000 : Int) * 33627083510459521 * 33627083510459521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G016082Y * q11EdgeS005G016082Y) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G016082Y ^ 2) = (q11EdgeS005G016082Y * q11EdgeS005G016082Y) := pow_two q11EdgeS005G016082Y
  have hBridge16 : (q11EdgeS005G016082Y ^ 2) = N3.frac (1239027886372007740761000000000000) (1130780745419418622183408579549441) := hBridge15.trans hBridge14
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1130780745419418622183408579549441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((34835896528845604896543809028250319568441 : Int) * 1130780745419418622183408579549441 + (1239027886372007740761000000000000 : Int) * 28269518635485465554585214488736025000000) * (28269518635485465554585214488736025000000 : Int) = (65811593688145798415568809028250319568441 : Int) * 28269518635485465554585214488736025000000 * 1130780745419418622183408579549441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G016082F00U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = N3.frac (65811593688145798415568809028250319568441) (28269518635485465554585214488736025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G016082F00LogArgument = N3.frac (65811593688145798415568809028250319568441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65811593688145798415568809028250319568441 : Int) * 28269518635485465554585214488736025000000 = (65811593688145798415568809028250319568441 : Int) * 28269518635485465554585214488736025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G016082F00U ^ 2) + (q11EdgeS005G016082Y ^ 2)) = q11EdgeS005G016082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G016082F00AtanArgument_exact : q11EdgeS005G016082F00U / q11EdgeS005G016082Y = q11EdgeS005G016082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G016082F00U = N3.frac (186643769059793702229) (168135417552297605000) := by simp only [q11EdgeS005G016082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (35199827931000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (186643769059793702229 : Int) * 33627083510459521 * (58666379885000000000 : Int) = (62214589686597900743 : Int) * 168135417552297605000 * (35199827931000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F00U / q11EdgeS005G016082Y) = N3.frac (62214589686597900743) (58666379885000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G016082F00AtanArgument = N3.frac (62214589686597900743) (58666379885000000000) := by simp only [q11EdgeS005G016082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62214589686597900743 : Int) * 58666379885000000000 = (62214589686597900743 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F00U / q11EdgeS005G016082Y) = q11EdgeS005G016082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G016082F00LogK : Int := 1
def q11EdgeS005G016082F00LogDown : Rat := ((1279834535487 : Rat) / 1099511627776)
def q11EdgeS005G016082F00LogUp : Rat := ((19997414617 : Rat) / 17179869184)
def q11EdgeS005G016082F00LogY : Rat := ((180322907711 : Rat) / 2379346163263)
theorem q11EdgeS005G016082F00LogK_exact : logRed q11EdgeS005G016082F00LogArgument = q11EdgeS005G016082F00LogK := by
  have hBridge1 : q11EdgeS005G016082F00LogArgument = N3.frac (65811593688145798415568809028250319568441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28269518635485465554585214488736025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-8436500293218159173428833108479762558839 : Int) * 65811593688145798415568809028250319568441 + (19640218731926127548009303241838447530574 : Int) * 28269518635485465554585214488736025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G016082F00LogArgument.num = (65811593688145798415568809028250319568441 : Int) ∧ q11EdgeS005G016082F00LogArgument.den = (28269518635485465554585214488736025000000 : Nat) := N3.canonical hInt2 (-8436500293218159173428833108479762558839) (19640218731926127548009303241838447530574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 65811593688145798415568809028250319568441 := by decide +kernel
  have hInt6 : (65811593688145798415568809028250319568441 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 65811593688145798415568809028250319568441 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28269518635485465554585214488736025000000 := by decide +kernel
  have hInt9 : (28269518635485465554585214488736025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28269518635485465554585214488736025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (56539037270970931109170428977472050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65811593688145798415568809028250319568441 : Int) * 1 * (56539037270970931109170428977472050000000 : Int) = (65811593688145798415568809028250319568441 : Int) * 28269518635485465554585214488736025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F00LogArgument / pow2z (1 : Int)) = N3.frac (65811593688145798415568809028250319568441) (56539037270970931109170428977472050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (56539037270970931109170428977472050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (65811593688145798415568809028250319568441 : Int) * 3 ≤ (4 : Int) * 56539037270970931109170428977472050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G016082F00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (56539037270970931109170428977472050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 56539037270970931109170428977472050000000 ≤ (65811593688145798415568809028250319568441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G016082F00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G016082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G016082F00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 65811593688145798415568809028250319568441 : Int) - (Nat.log2 28269518635485465554585214488736025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G016082F00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G016082F00LogDown_exact : rdn (q11EdgeS005G016082F00LogArgument / pow2z q11EdgeS005G016082F00LogK) = q11EdgeS005G016082F00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogArgument = N3.frac (65811593688145798415568809028250319568441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56539037270970931109170428977472050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65811593688145798415568809028250319568441 : Int) * 1 * (56539037270970931109170428977472050000000 : Int) = (65811593688145798415568809028250319568441 : Int) * 28269518635485465554585214488736025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F00LogArgument / pow2z q11EdgeS005G016082F00LogK) = N3.frac (65811593688145798415568809028250319568441) (56539037270970931109170428977472050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56539037270970931109170428977472050000000 : Nat) := by decide +kernel
  have hInt17 : (1279834535487 : Int) * 56539037270970931109170428977472050000000 ≤ (65811593688145798415568809028250319568441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (65811593688145798415568809028250319568441 : Int) * 1099511627776 < ((1279834535487 : Int)+1) * 56539037270970931109170428977472050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G016082F00LogArgument / pow2z q11EdgeS005G016082F00LogK)) = N3.frac (1279834535487) 1099511627776 := root129_rdn_cert (1279834535487 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F00LogDown = N3.frac (1279834535487) (1099511627776) := by simp only [q11EdgeS005G016082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1279834535487 : Int) * 1099511627776 = (1279834535487 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G016082F00LogArgument / pow2z q11EdgeS005G016082F00LogK)) = q11EdgeS005G016082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F00LogUp_exact : rup (q11EdgeS005G016082F00LogArgument / pow2z q11EdgeS005G016082F00LogK) = q11EdgeS005G016082F00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G016082F00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G016082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G016082F00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogArgument = N3.frac (65811593688145798415568809028250319568441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28269518635485465554585214488736025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56539037270970931109170428977472050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65811593688145798415568809028250319568441 : Int) * 1 * (56539037270970931109170428977472050000000 : Int) = (65811593688145798415568809028250319568441 : Int) * 28269518635485465554585214488736025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F00LogArgument / pow2z q11EdgeS005G016082F00LogK) = N3.frac (65811593688145798415568809028250319568441) (56539037270970931109170428977472050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56539037270970931109170428977472050000000 : Nat) := by decide +kernel
  have hInt17 : ((1279834535488 : Int)-1) * 56539037270970931109170428977472050000000 < (65811593688145798415568809028250319568441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (65811593688145798415568809028250319568441 : Int) * 1099511627776 ≤ (1279834535488 : Int) * 56539037270970931109170428977472050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G016082F00LogArgument / pow2z q11EdgeS005G016082F00LogK)) = N3.frac (1279834535488) 1099511627776 := root129_rup_cert (1279834535488 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G016082F00LogUp = N3.frac (19997414617) (17179869184) := by simp only [q11EdgeS005G016082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1279834535488 : Int) * 17179869184 = (19997414617 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G016082F00LogArgument / pow2z q11EdgeS005G016082F00LogK)) = q11EdgeS005G016082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G016082F00LogY_exact : logCoordinate q11EdgeS005G016082F00LogDown = q11EdgeS005G016082F00LogY := by
  have hBridge1 : q11EdgeS005G016082F00LogDown = N3.frac (1279834535487) (1099511627776) := by simp only [q11EdgeS005G016082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1279834535487 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (180322907711 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G016082F00LogDown - (1 : Rat)) = N3.frac (180322907711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1279834535487 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2379346163263 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G016082F00LogDown + (1 : Rat)) = N3.frac (2379346163263) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (180322907711 : Int) * 1099511627776 * (2379346163263 : Int) = (180322907711 : Int) * 1099511627776 * (2379346163263 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G016082F00LogDown - (1 : Rat)) / (q11EdgeS005G016082F00LogDown + (1 : Rat))) = N3.frac (180322907711) (2379346163263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G016082F00LogDown = ((q11EdgeS005G016082F00LogDown - (1 : Rat)) / (q11EdgeS005G016082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G016082F00LogDown = N3.frac (180322907711) (2379346163263) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180322907711 : Int) * 2379346163263 = (180322907711 : Int) * 2379346163263 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G016082F00LogDown = q11EdgeS005G016082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G016082F00LogH0 : Rat := ((20188920535001542765765053007535242559313685218912340302293558365446540551747395197746508259476805283045358696260239940601543532 : Rat) / 20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785)
def q11EdgeS005G016082F00LogH1 : Rat := ((1190537994346024584762731428511322366033515109250980425337267278977386463474771559223178817410269083107 : Rat) / 3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265)
def q11EdgeS005G016082F00LogH2 : Rat := ((126259792694183385673340669734079219387425947762698600237377156542064103094112 : Rat) / 628708053062245759985458844258785316202222129440770609774342303978086987058185)
def q11EdgeS005G016082F00LogH3 : Rat := ((3187209296710672023218379396531164252689738239642095 : Rat) / 22210777292339142141669120731994881376057828703630773)
def q11EdgeS005G016082F00LogH4 : Rat := ((62566816970386093568214548 : Rat) / 560467528298801506429909731)
def q11EdgeS005G016082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F00LogP1 : Rat := ((32516351045349823259521 : Rat) / 5661288164634358650807169)
def q11EdgeS005G016082F00LogP2 : Rat := ((1057313085304422543845704325411791896917149441 : Rat) / 32050183683029065139493680709949323774975221794561)
def q11EdgeS005G016082F00LogP3 : Rat := ((34379963446600506836534224379209518328254046016230408693734483077761 : Rat) / 181445325559089685421488843941929384185345491902098300079175268103344007809)
def q11EdgeS005G016082F00LogP4 : Rat := ((1117910960355957103046771893799460944266076758652309957895644390216688881290623369126612481 : Rat) / 1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721)
def q11EdgeS005G016082F00LogP5 : Rat := ((36350385224378450575636046277020205119528829245890147177902475977377879872148542685346591384156238982048460681601 : Rat) / 5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849)
def q11EdgeS005G016082F00LogP6 : Rat := ((1181981886589587001094600071431094906680914001831316235601919299333970884150884462537496124889074664748813631321846524144263271172773121 : Rat) / 32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481)
theorem q11EdgeS005G016082F00LogH6_exact : hsum (q11EdgeS005G016082F00LogY ^ 2) 6 0 = q11EdgeS005G016082F00LogH6 := by
  have hBridge1 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge8 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G016082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G016082F00LogH5_exact : hsum (q11EdgeS005G016082F00LogY ^ 2) 5 1 = q11EdgeS005G016082F00LogH5 := by
  have hBridge1 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge8 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32516351045349823259521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5661288164634358650807169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH6)) = q11EdgeS005G016082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 5 0 q11EdgeS005G016082F00LogH6 q11EdgeS005G016082F00LogH5 q11EdgeS005G016082F00LogH6_exact hBridge32
theorem q11EdgeS005G016082F00LogH4_exact : hsum (q11EdgeS005G016082F00LogY ^ 2) 4 2 = q11EdgeS005G016082F00LogH4 := by
  have hBridge1 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge8 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogH4 = N3.frac (62566816970386093568214548) (560467528298801506429909731) := by simp only [q11EdgeS005G016082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (62274169810977945158878859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32516351045349823259521 : Int) * (1 : Int) * (62274169810977945158878859 : Int) = (32516351045349823259521 : Int) * 5661288164634358650807169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH5) = N3.frac (32516351045349823259521) (62274169810977945158878859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62274169810977945158878859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (560467528298801506429909731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 62274169810977945158878859 + (32516351045349823259521 : Int) * 9) * (560467528298801506429909731 : Int) = (62566816970386093568214548 : Int) * 9 * 62274169810977945158878859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH5)) = N3.frac (62566816970386093568214548) (560467528298801506429909731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (560467528298801506429909731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (560467528298801506429909731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62566816970386093568214548 : Int) * 560467528298801506429909731 = (62566816970386093568214548 : Int) * 560467528298801506429909731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH5)) = q11EdgeS005G016082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 4 1 q11EdgeS005G016082F00LogH5 q11EdgeS005G016082F00LogH4 q11EdgeS005G016082F00LogH5_exact hBridge32
theorem q11EdgeS005G016082F00LogH3_exact : hsum (q11EdgeS005G016082F00LogY ^ 2) 3 3 = q11EdgeS005G016082F00LogH3 := by
  have hBridge1 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge8 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogH3 = N3.frac (3187209296710672023218379396531164252689738239642095) (22210777292339142141669120731994881376057828703630773) := by simp only [q11EdgeS005G016082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F00LogH4 = N3.frac (62566816970386093568214548) (560467528298801506429909731) := by simp only [q11EdgeS005G016082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (560467528298801506429909731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3172968184619877448809874390284983053722546957661539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32516351045349823259521 : Int) * (62566816970386093568214548 : Int) * (3172968184619877448809874390284983053722546957661539 : Int) = (2034444584399224915500715178025885566741611711508 : Int) * 5661288164634358650807169 * 560467528298801506429909731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH4) = N3.frac (2034444584399224915500715178025885566741611711508) (3172968184619877448809874390284983053722546957661539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3172968184619877448809874390284983053722546957661539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22210777292339142141669120731994881376057828703630773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3172968184619877448809874390284983053722546957661539 + (2034444584399224915500715178025885566741611711508 : Int) * 7) * (22210777292339142141669120731994881376057828703630773 : Int) = (3187209296710672023218379396531164252689738239642095 : Int) * 7 * 3172968184619877448809874390284983053722546957661539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH4)) = N3.frac (3187209296710672023218379396531164252689738239642095) (22210777292339142141669120731994881376057828703630773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22210777292339142141669120731994881376057828703630773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22210777292339142141669120731994881376057828703630773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3187209296710672023218379396531164252689738239642095 : Int) * 22210777292339142141669120731994881376057828703630773 = (3187209296710672023218379396531164252689738239642095 : Int) * 22210777292339142141669120731994881376057828703630773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH4)) = q11EdgeS005G016082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 3 2 q11EdgeS005G016082F00LogH4 q11EdgeS005G016082F00LogH3 q11EdgeS005G016082F00LogH4_exact hBridge32
theorem q11EdgeS005G016082F00LogH2_exact : hsum (q11EdgeS005G016082F00LogY ^ 2) 2 4 = q11EdgeS005G016082F00LogH2 := by
  have hBridge1 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge8 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogH2 = N3.frac (126259792694183385673340669734079219387425947762698600237377156542064103094112) (628708053062245759985458844258785316202222129440770609774342303978086987058185) := by simp only [q11EdgeS005G016082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F00LogH3 = N3.frac (3187209296710672023218379396531164252689738239642095) (22210777292339142141669120731994881376057828703630773) := by simp only [q11EdgeS005G016082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22210777292339142141669120731994881376057828703630773 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (125741610612449151997091768851757063240444425888154121954868460795617397411637 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32516351045349823259521 : Int) * (3187209296710672023218379396531164252689738239642095 : Int) * (125741610612449151997091768851757063240444425888154121954868460795617397411637 : Int) = (103636416346846735249780176464431229396304374908895656501739149289341136495 : Int) * 5661288164634358650807169 * 22210777292339142141669120731994881376057828703630773 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH3) = N3.frac (103636416346846735249780176464431229396304374908895656501739149289341136495) (125741610612449151997091768851757063240444425888154121954868460795617397411637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (125741610612449151997091768851757063240444425888154121954868460795617397411637 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (628708053062245759985458844258785316202222129440770609774342303978086987058185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 125741610612449151997091768851757063240444425888154121954868460795617397411637 + (103636416346846735249780176464431229396304374908895656501739149289341136495 : Int) * 5) * (628708053062245759985458844258785316202222129440770609774342303978086987058185 : Int) = (126259792694183385673340669734079219387425947762698600237377156542064103094112 : Int) * 5 * 125741610612449151997091768851757063240444425888154121954868460795617397411637 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH3)) = N3.frac (126259792694183385673340669734079219387425947762698600237377156542064103094112) (628708053062245759985458844258785316202222129440770609774342303978086987058185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (628708053062245759985458844258785316202222129440770609774342303978086987058185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (628708053062245759985458844258785316202222129440770609774342303978086987058185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (126259792694183385673340669734079219387425947762698600237377156542064103094112 : Int) * 628708053062245759985458844258785316202222129440770609774342303978086987058185 = (126259792694183385673340669734079219387425947762698600237377156542064103094112 : Int) * 628708053062245759985458844258785316202222129440770609774342303978086987058185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH3)) = q11EdgeS005G016082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 2 3 q11EdgeS005G016082F00LogH3 q11EdgeS005G016082F00LogH2 q11EdgeS005G016082F00LogH3_exact hBridge32
theorem q11EdgeS005G016082F00LogH1_exact : hsum (q11EdgeS005G016082F00LogY ^ 2) 1 5 = q11EdgeS005G016082F00LogH1 := by
  have hBridge1 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge8 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogH1 = N3.frac (1190537994346024584762731428511322366033515109250980425337267278977386463474771559223178817410269083107) (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265) := by simp only [q11EdgeS005G016082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F00LogH2 = N3.frac (126259792694183385673340669734079219387425947762698600237377156542064103094112) (628708053062245759985458844258785316202222129440770609774342303978086987058185) := by simp only [q11EdgeS005G016082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (628708053062245759985458844258785316202222129440770609774342303978086987058185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32516351045349823259521 : Int) * (126259792694183385673340669734079219387425947762698600237377156542064103094112 : Int) * (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 : Int) = (4105507742157161910387693889262298183880540721215480643817035853939818106338587998236749641263040352 : Int) * 5661288164634358650807169 * 628708053062245759985458844258785316202222129440770609774342303978086987058185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH2) = N3.frac (4105507742157161910387693889262298183880540721215480643817035853939818106338587998236749641263040352) (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 + (4105507742157161910387693889262298183880540721215480643817035853939818106338587998236749641263040352 : Int) * 3) * (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 : Int) = (1190537994346024584762731428511322366033515109250980425337267278977386463474771559223178817410269083107 : Int) * 3 * 3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH2)) = N3.frac (1190537994346024584762731428511322366033515109250980425337267278977386463474771559223178817410269083107) (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1190537994346024584762731428511322366033515109250980425337267278977386463474771559223178817410269083107 : Int) * 3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 = (1190537994346024584762731428511322366033515109250980425337267278977386463474771559223178817410269083107 : Int) * 3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH2)) = q11EdgeS005G016082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 1 4 q11EdgeS005G016082F00LogH2 q11EdgeS005G016082F00LogH1 q11EdgeS005G016082F00LogH2_exact hBridge32
theorem q11EdgeS005G016082F00LogH0_exact : hsum (q11EdgeS005G016082F00LogY ^ 2) 0 6 = q11EdgeS005G016082F00LogH0 := by
  have hBridge1 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge6 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge8 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G016082F00LogH0 = N3.frac (20188920535001542765765053007535242559313685218912340302293558365446540551747395197746508259476805283045358696260239940601543532) (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785) := by simp only [q11EdgeS005G016082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G016082F00LogH1 = N3.frac (1190537994346024584762731428511322366033515109250980425337267278977386463474771559223178817410269083107) (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265) := by simp only [q11EdgeS005G016082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32516351045349823259521 : Int) * (1190537994346024584762731428511322366033515109250980425337267278977386463474771559223178817410269083107 : Int) * (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 : Int) = (38711951356982038480111053351518579069830700910456240632137375757477096678263390293185337326318587198818993731405182778011747 : Int) * 5661288164634358650807169 * 3559297459811602268557031203866180203548903705589294834080350729370339936105298913674826203307018128265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH1) = N3.frac (38711951356982038480111053351518579069830700910456240632137375757477096678263390293185337326318587198818993731405182778011747) (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 + (38711951356982038480111053351518579069830700910456240632137375757477096678263390293185337326318587198818993731405182778011747 : Int) * 1) * (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 : Int) = (20188920535001542765765053007535242559313685218912340302293558365446540551747395197746508259476805283045358696260239940601543532 : Int) * 1 * 20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH1)) = N3.frac (20188920535001542765765053007535242559313685218912340302293558365446540551747395197746508259476805283045358696260239940601543532) (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20188920535001542765765053007535242559313685218912340302293558365446540551747395197746508259476805283045358696260239940601543532 : Int) * 20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 = (20188920535001542765765053007535242559313685218912340302293558365446540551747395197746508259476805283045358696260239940601543532 : Int) * 20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G016082F00LogY ^ 2) * q11EdgeS005G016082F00LogH1)) = q11EdgeS005G016082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 0 5 q11EdgeS005G016082F00LogH1 q11EdgeS005G016082F00LogH0 q11EdgeS005G016082F00LogH1_exact hBridge32
theorem q11EdgeS005G016082F00LogP0_exact : (q11EdgeS005G016082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F00LogP0 := by
  have hBridge1 : q11EdgeS005G016082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G016082F00LogP1_exact : (q11EdgeS005G016082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F00LogP1 := by
  have hBridge1 : q11EdgeS005G016082F00LogP1 = N3.frac (32516351045349823259521) (5661288164634358650807169) := by simp only [q11EdgeS005G016082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge10 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (32516351045349823259521 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 1 * 5661288164634358650807169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F00LogP0 * (q11EdgeS005G016082F00LogY ^ 2)) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32516351045349823259521 : Int) * 5661288164634358650807169 = (32516351045349823259521 : Int) * 5661288164634358650807169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F00LogP0 * (q11EdgeS005G016082F00LogY ^ 2)) = q11EdgeS005G016082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 0 q11EdgeS005G016082F00LogP0 q11EdgeS005G016082F00LogP1 q11EdgeS005G016082F00LogP0_exact hBridge19
theorem q11EdgeS005G016082F00LogP2_exact : (q11EdgeS005G016082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F00LogP2 := by
  have hBridge1 : q11EdgeS005G016082F00LogP2 = N3.frac (1057313085304422543845704325411791896917149441) (32050183683029065139493680709949323774975221794561) := by simp only [q11EdgeS005G016082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F00LogP1 = N3.frac (32516351045349823259521) (5661288164634358650807169) := by simp only [q11EdgeS005G016082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge10 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge9.trans hBridge8
  have hInt11 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32050183683029065139493680709949323774975221794561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32516351045349823259521 : Int) * (32516351045349823259521 : Int) * (32050183683029065139493680709949323774975221794561 : Int) = (1057313085304422543845704325411791896917149441 : Int) * 5661288164634358650807169 * 5661288164634358650807169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F00LogP1 * (q11EdgeS005G016082F00LogY ^ 2)) = N3.frac (1057313085304422543845704325411791896917149441) (32050183683029065139493680709949323774975221794561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32050183683029065139493680709949323774975221794561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32050183683029065139493680709949323774975221794561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1057313085304422543845704325411791896917149441 : Int) * 32050183683029065139493680709949323774975221794561 = (1057313085304422543845704325411791896917149441 : Int) * 32050183683029065139493680709949323774975221794561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F00LogP1 * (q11EdgeS005G016082F00LogY ^ 2)) = q11EdgeS005G016082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 1 q11EdgeS005G016082F00LogP1 q11EdgeS005G016082F00LogP2 q11EdgeS005G016082F00LogP1_exact hBridge19
theorem q11EdgeS005G016082F00LogP3_exact : (q11EdgeS005G016082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F00LogP3 := by
  have hBridge1 : q11EdgeS005G016082F00LogP3 = N3.frac (34379963446600506836534224379209518328254046016230408693734483077761) (181445325559089685421488843941929384185345491902098300079175268103344007809) := by simp only [q11EdgeS005G016082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F00LogP2 = N3.frac (1057313085304422543845704325411791896917149441) (32050183683029065139493680709949323774975221794561) := by simp only [q11EdgeS005G016082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge10 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge9.trans hBridge8
  have hInt11 : (32050183683029065139493680709949323774975221794561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (181445325559089685421488843941929384185345491902098300079175268103344007809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1057313085304422543845704325411791896917149441 : Int) * (32516351045349823259521 : Int) * (181445325559089685421488843941929384185345491902098300079175268103344007809 : Int) = (34379963446600506836534224379209518328254046016230408693734483077761 : Int) * 32050183683029065139493680709949323774975221794561 * 5661288164634358650807169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F00LogP2 * (q11EdgeS005G016082F00LogY ^ 2)) = N3.frac (34379963446600506836534224379209518328254046016230408693734483077761) (181445325559089685421488843941929384185345491902098300079175268103344007809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181445325559089685421488843941929384185345491902098300079175268103344007809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (181445325559089685421488843941929384185345491902098300079175268103344007809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34379963446600506836534224379209518328254046016230408693734483077761 : Int) * 181445325559089685421488843941929384185345491902098300079175268103344007809 = (34379963446600506836534224379209518328254046016230408693734483077761 : Int) * 181445325559089685421488843941929384185345491902098300079175268103344007809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F00LogP2 * (q11EdgeS005G016082F00LogY ^ 2)) = q11EdgeS005G016082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 2 q11EdgeS005G016082F00LogP2 q11EdgeS005G016082F00LogP3 q11EdgeS005G016082F00LogP2_exact hBridge19
theorem q11EdgeS005G016082F00LogP4_exact : (q11EdgeS005G016082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F00LogP4 := by
  have hBridge1 : q11EdgeS005G016082F00LogP4 = N3.frac (1117910960355957103046771893799460944266076758652309957895644390216688881290623369126612481) (1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721) := by simp only [q11EdgeS005G016082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F00LogP3 = N3.frac (34379963446600506836534224379209518328254046016230408693734483077761) (181445325559089685421488843941929384185345491902098300079175268103344007809) := by simp only [q11EdgeS005G016082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge10 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge9.trans hBridge8
  have hInt11 : (181445325559089685421488843941929384185345491902098300079175268103344007809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34379963446600506836534224379209518328254046016230408693734483077761 : Int) * (32516351045349823259521 : Int) * (1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721 : Int) = (1117910960355957103046771893799460944266076758652309957895644390216688881290623369126612481 : Int) * 181445325559089685421488843941929384185345491902098300079175268103344007809 * 5661288164634358650807169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F00LogP3 * (q11EdgeS005G016082F00LogY ^ 2)) = N3.frac (1117910960355957103046771893799460944266076758652309957895644390216688881290623369126612481) (1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1117910960355957103046771893799460944266076758652309957895644390216688881290623369126612481 : Int) * 1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721 = (1117910960355957103046771893799460944266076758652309957895644390216688881290623369126612481 : Int) * 1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F00LogP3 * (q11EdgeS005G016082F00LogY ^ 2)) = q11EdgeS005G016082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 3 q11EdgeS005G016082F00LogP3 q11EdgeS005G016082F00LogP4 q11EdgeS005G016082F00LogP3_exact hBridge19
theorem q11EdgeS005G016082F00LogP5_exact : (q11EdgeS005G016082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F00LogP5 := by
  have hBridge1 : q11EdgeS005G016082F00LogP5 = N3.frac (36350385224378450575636046277020205119528829245890147177902475977377879872148542685346591384156238982048460681601) (5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849) := by simp only [q11EdgeS005G016082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F00LogP4 = N3.frac (1117910960355957103046771893799460944266076758652309957895644390216688881290623369126612481) (1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721) := by simp only [q11EdgeS005G016082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge10 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge9.trans hBridge8
  have hInt11 : (1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1117910960355957103046771893799460944266076758652309957895644390216688881290623369126612481 : Int) * (32516351045349823259521 : Int) * (5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849 : Int) = (36350385224378450575636046277020205119528829245890147177902475977377879872148542685346591384156238982048460681601 : Int) * 1027214274115902530608089813525593132337345946779017268132857353353633459193448459935014777289182721 * 5661288164634358650807169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F00LogP4 * (q11EdgeS005G016082F00LogY ^ 2)) = N3.frac (36350385224378450575636046277020205119528829245890147177902475977377879872148542685346591384156238982048460681601) (5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36350385224378450575636046277020205119528829245890147177902475977377879872148542685346591384156238982048460681601 : Int) * 5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849 = (36350385224378450575636046277020205119528829245890147177902475977377879872148542685346591384156238982048460681601 : Int) * 5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F00LogP4 * (q11EdgeS005G016082F00LogY ^ 2)) = q11EdgeS005G016082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 4 q11EdgeS005G016082F00LogP4 q11EdgeS005G016082F00LogP5 q11EdgeS005G016082F00LogP4_exact hBridge19
theorem q11EdgeS005G016082F00LogP6_exact : (q11EdgeS005G016082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F00LogP6 := by
  have hBridge1 : q11EdgeS005G016082F00LogP6 = N3.frac (1181981886589587001094600071431094906680914001831316235601919299333970884150884462537496124889074664748813631321846524144263271172773121) (32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481) := by simp only [q11EdgeS005G016082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G016082F00LogP5 = N3.frac (36350385224378450575636046277020205119528829245890147177902475977377879872148542685346591384156238982048460681601) (5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849) := by simp only [q11EdgeS005G016082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge8 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge10 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge9.trans hBridge8
  have hInt11 : (5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36350385224378450575636046277020205119528829245890147177902475977377879872148542685346591384156238982048460681601 : Int) * (32516351045349823259521 : Int) * (32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481 : Int) = (1181981886589587001094600071431094906680914001831316235601919299333970884150884462537496124889074664748813631321846524144263271172773121 : Int) * 5815356012595832821727255975233397974096350510245853986049472147096410809543760983392012387345017805439116797266618977726849 * 5661288164634358650807169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G016082F00LogP5 * (q11EdgeS005G016082F00LogY ^ 2)) = N3.frac (1181981886589587001094600071431094906680914001831316235601919299333970884150884462537496124889074664748813631321846524144263271172773121) (32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1181981886589587001094600071431094906680914001831316235601919299333970884150884462537496124889074664748813631321846524144263271172773121 : Int) * 32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481 = (1181981886589587001094600071431094906680914001831316235601919299333970884150884462537496124889074664748813631321846524144263271172773121 : Int) * 32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G016082F00LogP5 * (q11EdgeS005G016082F00LogY ^ 2)) = q11EdgeS005G016082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00LogY ^ 2) 5 q11EdgeS005G016082F00LogP5 q11EdgeS005G016082F00LogP6 q11EdgeS005G016082F00LogP5_exact hBridge19
def q11EdgeS005G016082F00LogPositive : QI := ⟨((464550190819 : Rat) / 549755813888), ((116137547705 : Rat) / 137438953472)⟩
theorem q11EdgeS005G016082F00LogPositive_exact : logPos q11EdgeS005G016082F00LogArgument q11EdgeS005G016082F00LogK = q11EdgeS005G016082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G016082F00LogArgument q11EdgeS005G016082F00LogK q11EdgeS005G016082F00LogDown q11EdgeS005G016082F00LogUp q11EdgeS005G016082F00LogY q11EdgeS005G016082F00LogH0 q11EdgeS005G016082F00LogP6 q11EdgeS005G016082F00LogPositive
    q11EdgeS005G016082F00LogDown_exact q11EdgeS005G016082F00LogUp_exact q11EdgeS005G016082F00LogY_exact q11EdgeS005G016082F00LogH0_exact q11EdgeS005G016082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F00LogDown = N3.frac (1279834535487) (1099511627776) := by simp only [q11EdgeS005G016082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F00LogUp = N3.frac (19997414617) (17179869184) := by simp only [q11EdgeS005G016082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F00LogY = N3.frac (180322907711) (2379346163263) := by simp only [q11EdgeS005G016082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G016082F00LogH0 = N3.frac (20188920535001542765765053007535242559313685218912340302293558365446540551747395197746508259476805283045358696260239940601543532) (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785) := by simp only [q11EdgeS005G016082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F00LogP6 = N3.frac (1181981886589587001094600071431094906680914001831316235601919299333970884150884462537496124889074664748813631321846524144263271172773121) (32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481) := by simp only [q11EdgeS005G016082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1279834535487 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G016082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2379346163263 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2379346163263 ≤ (180322907711 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G016082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (180322907711 : Int) * (20188920535001542765765053007535242559313685218912340302293558365446540551747395197746508259476805283045358696260239940601543532 : Int) * (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 : Int) = (3640524854417795941393671343786800531603121103229234772129507166762208543216964564027888204046135200199705449212626527647808256144984975252 : Int) * 2379346163263 * 20150208583644560727284941954183723980243854518001884061661420989689063455069131807453322922150486695846539702528834757823531785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0) = N3.frac (3640524854417795941393671343786800531603121103229234772129507166762208543216964564027888204046135200199705449212626527647808256144984975252) (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3640524854417795941393671343786800531603121103229234772129507166762208543216964564027888204046135200199705449212626527647808256144984975252 : Int) * (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 : Int) = (7281049708835591882787342687573601063206242206458469544259014333524417086433929128055776408092270400399410898425253055295616512289969950504 : Int) * 1 * 47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) = N3.frac (7281049708835591882787342687573601063206242206458469544259014333524417086433929128055776408092270400399410898425253055295616512289969950504) (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (78333800799418246776639058193326145236803941536311080071624438644050498914574254568386961846326299748158784235628217037622997645283147185404044276808990978269503 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (180322907711 : Int) * (1181981886589587001094600071431094906680914001831316235601919299333970884150884462537496124889074664748813631321846524144263271172773121 : Int) * (78333800799418246776639058193326145236803941536311080071624438644050498914574254568386961846326299748158784235628217037622997645283147185404044276808990978269503 : Int) = (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031 : Int) * 2379346163263 * 32922406167244044663480886890534671639787506991283876390253846032496675183461999259809450450693590094324736572944309036607652439623319574026652980481 := by decide +kernel
  have hBridge31 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) = N3.frac (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031) (78333800799418246776639058193326145236803941536311080071624438644050498914574254568386961846326299748158784235628217037622997645283147185404044276808990978269503) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2379346163263 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (180322907711 : Int) * (180322907711 : Int) * (5661288164634358650807169 : Int) = (32516351045349823259521 : Int) * 2379346163263 * 2379346163263 := by decide +kernel
  have hBridge36 : (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) = N3.frac (32516351045349823259521) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G016082F00LogY ^ 2) = (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogY) := pow_two q11EdgeS005G016082F00LogY
  have hBridge38 : (q11EdgeS005G016082F00LogY ^ 2) = N3.frac (32516351045349823259521) (5661288164634358650807169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5661288164634358650807169 - (32516351045349823259521 : Int) * 1) * (5661288164634358650807169 : Int) = (5628771813589008827547648 : Int) * 1 * 5661288164634358650807169 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2)) = N3.frac (5628771813589008827547648) (5661288164634358650807169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (78333800799418246776639058193326145236803941536311080071624438644050498914574254568386961846326299748158784235628217037622997645283147185404044276808990978269503 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5661288164634358650807169 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (77883880341134191587074194327281505618125922845687645440264569690176952146823948953426538897064586611350036236804842451850225529412970339407947440978562673278976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5628771813589008827547648 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031 : Int) * 5661288164634358650807169 * (77883880341134191587074194327281505618125922845687645440264569690176952146823948953426538897064586611350036236804842451850225529412970339407947440978562673278976 : Int) = (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031 : Int) * 78333800799418246776639058193326145236803941536311080071624438644050498914574254568386961846326299748158784235628217037622997645283147185404044276808990978269503 * (5628771813589008827547648 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))) = N3.frac (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031) (77883880341134191587074194327281505618125922845687645440264569690176952146823948953426538897064586611350036236804842451850225529412970339407947440978562673278976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (77883880341134191587074194327281505618125922845687645440264569690176952146823948953426538897064586611350036236804842451850225529412970339407947440978562673278976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031 : Int) * (38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488 : Int) = (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031 : Int) * 1 * 77883880341134191587074194327281505618125922845687645440264569690176952146823948953426538897064586611350036236804842451850225529412970339407947440978562673278976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2)))) = N3.frac (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031) (38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G016082F00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G016082F00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G016082F00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G016082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((19997414617 : Int) * 1099511627776 - (1279834535487 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G016082F00LogUp - q11EdgeS005G016082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1279834535487 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1279834535487 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1279834535487 : Int) = (1 : Int) * 1099511627776 * (1279834535487 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G016082F00LogUp - q11EdgeS005G016082F00LogDown) / q11EdgeS005G016082F00LogDown) = N3.frac (1) (1279834535487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7281049708835591882787342687573601063206242206458469544259014333524417086433929128055776408092270400399410898425253055295616512289969950504 : Int) * 38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488 - (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031 : Int) * 47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455) * (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) = (6830561229072127024022762475007981464844450473204212661173937146022966271731342636909287383493139699601153994968623261358904191702246889433475473265324128819986627 : Int) * 47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 * 38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) = N3.frac (6830561229072127024022762475007981464844450473204212661173937146022966271731342636909287383493139699601153994968623261358904191702246889433475473265324128819986627) (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G016082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6830561229072127024022762475007981464844450473204212661173937146022966271731342636909287383493139699601153994968623261358904191702246889433475473265324128819986627 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640) * (4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 : Int) = (3624619879648494456422641762422768603222544398080913912274318304831472509447750375764839116108519488686444336505148520133978189866575937912008766558607043831974132649523131508563 : Int) * 44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) + ((q11EdgeS005G016082F00LogK : Rat) * L2.lo)) = N3.frac (3624619879648494456422641762422768603222544398080913912274318304831472509447750375764839116108519488686444336505148520133978189866575937912008766558607043831974132649523131508563) (4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7281049708835591882787342687573601063206242206458469544259014333524417086433929128055776408092270400399410898425253055295616512289969950504 : Int) * 38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488 + (213138410651567765331986824661123334553104612877356122542100826348269415509901011537172750605392740883688585437588109711372119097774934234024436031 : Int) * 47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455) * (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) = (6830561229072619373751367596545898354409417668107030332829683838666038524640207139259115254829790568655052452200064581991265020235680159028591333363404725267218237 : Int) * 47944321482443854979784435517640705183394622458542131007119452945161289415170485354488500361778932156870590279046784319653538125055879814455 * 38941940170567095793537097163640752809062961422843822720132284845088476073411974476713269448532293305675018118402421225925112764706485169703973720489281336639488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) = N3.frac (6830561229072619373751367596545898354409417668107030332829683838666038524640207139259115254829790568655052452200064581991265020235680159028591333363404725267218237) (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1279834535487 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6830561229072619373751367596545898354409417668107030332829683838666038524640207139259115254829790568655052452200064581991265020235680159028591333363404725267218237 : Int) * 1279834535487 + (1 : Int) * 44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640) * (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) = (6830561229107762933055219388809465866589144628719904160792854922359047692608613090317606681110234314935487597927307150857862814830987261970083243673905550536752957 : Int) * 44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 * 1279834535487 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) + ((q11EdgeS005G016082F00LogUp - q11EdgeS005G016082F00LogDown) / q11EdgeS005G016082F00LogDown)) = N3.frac (6830561229107762933055219388809465866589144628719904160792854922359047692608613090317606681110234314935487597927307150857862814830987261970083243673905550536752957) (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G016082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6830561229107762933055219388809465866589144628719904160792854922359047692608613090317606681110234314935487597927307150857862814830987261970083243673905550536752957 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640) * (4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 : Int) = (3624619879651892961545535558837953520423226990734159510982793941960251542738520262010985936890407062487002181541820987200458184550365684106137878387584381868299055177519683016877 : Int) * 44977940897004995641535347224005069494467720443384615241752788996077189864790830520603826213054798768054645926754796515943505243235990371008089647165119943818608640 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) + ((q11EdgeS005G016082F00LogUp - q11EdgeS005G016082F00LogDown) / q11EdgeS005G016082F00LogDown)) + ((q11EdgeS005G016082F00LogK : Rat) * L2.hi)) = N3.frac (3624619879651892961545535558837953520423226990734159510982793941960251542738520262010985936890407062487002181541820987200458184550365684106137878387584381868299055177519683016877) (4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (929100381638 : Int) * 4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 ≤ (3624619879648494456422641762422768603222544398080913912274318304831472509447750375764839116108519488686444336505148520133978189866575937912008766558607043831974132649523131508563 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (3624619879648494456422641762422768603222544398080913912274318304831472509447750375764839116108519488686444336505148520133978189866575937912008766558607043831974132649523131508563 : Int) * 1099511627776 < ((929100381638 : Int)+1) * 4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) + ((q11EdgeS005G016082F00LogK : Rat) * L2.lo))) = N3.frac (929100381638) 1099511627776 := root129_rdn_cert (929100381638 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((929100381640 : Int)-1) * 4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 < (3624619879651892961545535558837953520423226990734159510982793941960251542738520262010985936890407062487002181541820987200458184550365684106137878387584381868299055177519683016877 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (3624619879651892961545535558837953520423226990734159510982793941960251542738520262010985936890407062487002181541820987200458184550365684106137878387584381868299055177519683016877 : Int) * 1099511627776 ≤ (929100381640 : Int) * 4289430703831195415643248293304926824042102856005155109572676562888831125716288616238005276971320988469566910434226657480574154208754574871834721294891352064000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) + ((q11EdgeS005G016082F00LogUp - q11EdgeS005G016082F00LogDown) / q11EdgeS005G016082F00LogDown)) + ((q11EdgeS005G016082F00LogK : Rat) * L2.hi))) = N3.frac (929100381640) 1099511627776 := root129_rup_cert (929100381640 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G016082F00LogPositive.lo = N3.frac (464550190819) (549755813888) := by simp only [q11EdgeS005G016082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G016082F00LogPositive.hi = N3.frac (116137547705) (137438953472) := by simp only [q11EdgeS005G016082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (929100381638 : Int) * 549755813888 = (464550190819 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) - ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) + ((q11EdgeS005G016082F00LogK : Rat) * L2.lo))) = q11EdgeS005G016082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (929100381640 : Int) * 137438953472 = (116137547705 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogH0)) + ((2 : Rat) * ((q11EdgeS005G016082F00LogY * q11EdgeS005G016082F00LogP6) / ((1 : Rat) - (q11EdgeS005G016082F00LogY ^ 2))))) + ((q11EdgeS005G016082F00LogUp - q11EdgeS005G016082F00LogDown) / q11EdgeS005G016082F00LogDown)) + ((q11EdgeS005G016082F00LogK : Rat) * L2.hi))) = q11EdgeS005G016082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G016082F00LogValue : QI := ⟨((464550190819 : Rat) / 549755813888), ((116137547705 : Rat) / 137438953472)⟩
theorem q11EdgeS005G016082F00LogValue_exact : logI q11EdgeS005G016082F00LogArgument = q11EdgeS005G016082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G016082F00LogArgument q11EdgeS005G016082F00LogK q11EdgeS005G016082F00LogPositive q11EdgeS005G016082F00LogValue q11EdgeS005G016082F00LogK_exact q11EdgeS005G016082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F00LogArgument = N3.frac (65811593688145798415568809028250319568441) (28269518635485465554585214488736025000000) := by simp only [q11EdgeS005G016082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28269518635485465554585214488736025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28269518635485465554585214488736025000000 < (65811593688145798415568809028250319568441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G016082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F00LogPositive.lo = N3.frac (464550190819) (549755813888) := by simp only [q11EdgeS005G016082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G016082F00LogPositive.hi = N3.frac (116137547705) (137438953472) := by simp only [q11EdgeS005G016082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G016082F00LogValue.lo = N3.frac (464550190819) (549755813888) := by simp only [q11EdgeS005G016082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G016082F00LogValue.hi = N3.frac (116137547705) (137438953472) := by simp only [q11EdgeS005G016082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (464550190819 : Int) * 549755813888 = (464550190819 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G016082F00LogPositive.lo = q11EdgeS005G016082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (116137547705 : Int) * 137438953472 = (116137547705 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G016082F00LogPositive.hi = q11EdgeS005G016082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G016082F00AtanMagnitude : Rat := ((62214589686597900743 : Rat) / 58666379885000000000)
def q11EdgeS005G016082F00AtanReduced : Rat := ((58666379885000000000 : Rat) / 62214589686597900743)
def q11EdgeS005G016082F00AtanRatio : Rat := ((48021750480206297771 : Rat) / 424857498401391602972)
def q11EdgeS005G016082F00AtanDown : Rat := ((62139038663 : Rat) / 549755813888)
def q11EdgeS005G016082F00AtanUp : Rat := ((124278077327 : Rat) / 1099511627776)
def q11EdgeS005G016082F00AtanIndex : Nat := 3
theorem q11EdgeS005G016082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G016082F00AtanArgument = q11EdgeS005G016082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G016082F00AtanArgument = N3.frac (62214589686597900743) (58666379885000000000) := by simp only [q11EdgeS005G016082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 58666379885000000000 ≤ (62214589686597900743 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G016082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G016082F00AtanMagnitude = N3.frac (62214589686597900743) (58666379885000000000) := by simp only [q11EdgeS005G016082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (62214589686597900743 : Int) * 58666379885000000000 = (62214589686597900743 : Int) * 58666379885000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G016082F00AtanArgument = q11EdgeS005G016082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G016082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G016082F00AtanMagnitude = q11EdgeS005G016082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G016082F00AtanMagnitude = N3.frac (62214589686597900743) (58666379885000000000) := by simp only [q11EdgeS005G016082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 58666379885000000000 < (62214589686597900743 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (58666379885000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 58666379885000000000 * (62214589686597900743 : Int) = (58666379885000000000 : Int) * 1 * (62214589686597900743 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G016082F00AtanMagnitude) = N3.frac (58666379885000000000) (62214589686597900743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G016082F00AtanReduced = N3.frac (58666379885000000000) (62214589686597900743) := by simp only [q11EdgeS005G016082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (58666379885000000000 : Int) * 62214589686597900743 = (58666379885000000000 : Int) * 62214589686597900743 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G016082F00AtanMagnitude) = q11EdgeS005G016082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G016082F00AtanIndex_exact : atIdx q11EdgeS005G016082F00AtanReduced = q11EdgeS005G016082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G016082F00AtanReduced = N3.frac (58666379885000000000) (62214589686597900743) := by simp only [q11EdgeS005G016082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (62214589686597900743 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 62214589686597900743 ≤ (58666379885000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (62214589686597900743 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 62214589686597900743 ≤ (58666379885000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (62214589686597900743 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 62214589686597900743 ≤ (58666379885000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G016082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G016082F00AtanIndex]
theorem q11EdgeS005G016082F00AtanRatio_exact : (q11EdgeS005G016082F00AtanReduced - (q11EdgeS005G016082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G016082F00AtanReduced * ((q11EdgeS005G016082F00AtanIndex : Rat) / 4)) = q11EdgeS005G016082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G016082F00AtanReduced = N3.frac (58666379885000000000) (62214589686597900743) := by simp only [q11EdgeS005G016082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G016082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G016082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G016082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G016082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (248858358746391602972 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((58666379885000000000 : Int) * 4 - (3 : Int) * 62214589686597900743) * (248858358746391602972 : Int) = (48021750480206297771 : Int) * 62214589686597900743 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G016082F00AtanReduced - ((q11EdgeS005G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (48021750480206297771) (248858358746391602972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58666379885000000000 : Int) * (3 : Int) * (62214589686597900743 : Int) = (43999784913750000000 : Int) * 62214589686597900743 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G016082F00AtanReduced * ((q11EdgeS005G016082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (43999784913750000000) (62214589686597900743) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 62214589686597900743 + (43999784913750000000 : Int) * 1) * (62214589686597900743 : Int) = (106214374600347900743 : Int) * 1 * 62214589686597900743 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G016082F00AtanReduced * ((q11EdgeS005G016082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (106214374600347900743) (62214589686597900743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (248858358746391602972 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (62214589686597900743 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (424857498401391602972 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (106214374600347900743 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (48021750480206297771 : Int) * 62214589686597900743 * (424857498401391602972 : Int) = (48021750480206297771 : Int) * 248858358746391602972 * (106214374600347900743 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G016082F00AtanReduced - ((q11EdgeS005G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F00AtanReduced * ((q11EdgeS005G016082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (48021750480206297771) (424857498401391602972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G016082F00AtanRatio = N3.frac (48021750480206297771) (424857498401391602972) := by simp only [q11EdgeS005G016082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (424857498401391602972 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (424857498401391602972 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (48021750480206297771 : Int) * 424857498401391602972 = (48021750480206297771 : Int) * 424857498401391602972 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G016082F00AtanReduced - ((q11EdgeS005G016082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G016082F00AtanReduced * ((q11EdgeS005G016082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G016082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G016082F00AtanDown_exact : rdn q11EdgeS005G016082F00AtanRatio = q11EdgeS005G016082F00AtanDown := by
  have hBridge1 : q11EdgeS005G016082F00AtanRatio = N3.frac (48021750480206297771) (424857498401391602972) := by simp only [q11EdgeS005G016082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (424857498401391602972 : Nat) := by decide +kernel
  have hInt3 : (124278077326 : Int) * 424857498401391602972 ≤ (48021750480206297771 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (48021750480206297771 : Int) * 1099511627776 < ((124278077326 : Int)+1) * 424857498401391602972 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G016082F00AtanRatio) = N3.frac (124278077326) 1099511627776 := root129_rdn_cert (124278077326 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (124278077326 : Int) * 549755813888 = (62139038663 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G016082F00AtanRatio) = q11EdgeS005G016082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G016082F00AtanUp_exact : rup q11EdgeS005G016082F00AtanRatio = q11EdgeS005G016082F00AtanUp := by
  have hBridge1 : q11EdgeS005G016082F00AtanRatio = N3.frac (48021750480206297771) (424857498401391602972) := by simp only [q11EdgeS005G016082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (424857498401391602972 : Nat) := by decide +kernel
  have hInt3 : ((124278077327 : Int)-1) * 424857498401391602972 < (48021750480206297771 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (48021750480206297771 : Int) * 1099511627776 ≤ (124278077327 : Int) * 424857498401391602972 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G016082F00AtanRatio) = N3.frac (124278077327) 1099511627776 := root129_rup_cert (124278077327 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G016082F00AtanUp = N3.frac (124278077327) (1099511627776) := by simp only [q11EdgeS005G016082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (124278077327 : Int) * 1099511627776 = (124278077327 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G016082F00AtanRatio) = q11EdgeS005G016082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G016082F00AtanH0 : Rat := ((8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G016082F00AtanH1 : Rat := ((9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G016082F00AtanH2 : Rat := ((18958769899965849543386289885441576542178591494905731061466603304775100437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G016082F00AtanH3 : Rat := ((8954122110306282819458408539100893335080673146335 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G016082F00AtanH4 : Rat := ((3289794662806573950993863 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G016082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G016082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G016082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G016082F00AtanP1 : Rat := ((3861260125961808827569 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G016082F00AtanP2 : Rat := ((14909329760342603773455436993039654374449761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G016082F00AtanP3 : Rat := ((57568800508426627265752731812781809117988701752494631736902261009 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G016082F00AtanP4 : Rat := ((222288113902637642871052266933847968043761754113608608022215468828230347858011512957121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G016082F00AtanP5 : Rat := ((858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G016082F00AtanP6 : Rat := ((3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G016082F00AtanH6_exact : hsum (-q11EdgeS005G016082F00AtanDown ^ 2) 6 0 = q11EdgeS005G016082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge8 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (-3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G016082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G016082F00AtanH5_exact : hsum (-q11EdgeS005G016082F00AtanDown ^ 2) 5 1 = q11EdgeS005G016082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge8 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (-3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G016082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3861260125961808827569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH6)) = q11EdgeS005G016082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F00AtanDown ^ 2) 5 0 q11EdgeS005G016082F00AtanH6 q11EdgeS005G016082F00AtanH5 q11EdgeS005G016082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f347893f68e80901 : q11EdgeS005G016082F00AtanH4 = N3.frac (3289794662806573950993863) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanH4_exact : hsum (-q11EdgeS005G016082F00AtanDown ^ 2) 4 2 = q11EdgeS005G016082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge8 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (-3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F00AtanH4 = N3.frac (3289794662806573950993863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f347893f68e80901
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G016082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3861260125961808827569 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3861260125961808827569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH5) = N3.frac (-3861260125961808827569) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3861260125961808827569 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3289794662806573950993863 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH5)) = N3.frac (3289794662806573950993863) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3289794662806573950993863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3289794662806573950993863 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH5)) = q11EdgeS005G016082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F00AtanDown ^ 2) 4 1 q11EdgeS005G016082F00AtanH5 q11EdgeS005G016082F00AtanH4 q11EdgeS005G016082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_23c2d6cef7a5cdf4 : q11EdgeS005G016082F00AtanH3 = N3.frac (8954122110306282819458408539100893335080673146335) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanH3_exact : hsum (-q11EdgeS005G016082F00AtanDown ^ 2) 3 3 = q11EdgeS005G016082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge8 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (-3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F00AtanH3 = N3.frac (8954122110306282819458408539100893335080673146335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23c2d6cef7a5cdf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F00AtanH4 = N3.frac (3289794662806573950993863) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f347893f68e80901
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3861260125961808827569 : Int) * (3289794662806573950993863 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12702752954096998132413051904443978434344209047 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH4) = N3.frac (-12702752954096998132413051904443978434344209047) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12702752954096998132413051904443978434344209047 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8954122110306282819458408539100893335080673146335 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH4)) = N3.frac (8954122110306282819458408539100893335080673146335) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8954122110306282819458408539100893335080673146335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8954122110306282819458408539100893335080673146335 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH4)) = q11EdgeS005G016082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F00AtanDown ^ 2) 3 2 q11EdgeS005G016082F00AtanH4 q11EdgeS005G016082F00AtanH3 q11EdgeS005G016082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d38deb1214f11afd : q11EdgeS005G016082F00AtanH2 = N3.frac (18958769899965849543386289885441576542178591494905731061466603304775100437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanH2_exact : hsum (-q11EdgeS005G016082F00AtanDown ^ 2) 2 4 = q11EdgeS005G016082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge8 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (-3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F00AtanH2 = N3.frac (18958769899965849543386289885441576542178591494905731061466603304775100437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d38deb1214f11afd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F00AtanH3 = N3.frac (8954122110306282819458408539100893335080673146335) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_23c2d6cef7a5cdf4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3861260125961808827569 : Int) * (8954122110306282819458408539100893335080673146335 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-34574194667518655076570672958067602403176515190116093888782768719309615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH3) = N3.frac (-34574194667518655076570672958067602403176515190116093888782768719309615) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-34574194667518655076570672958067602403176515190116093888782768719309615 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18958769899965849543386289885441576542178591494905731061466603304775100437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH3)) = N3.frac (18958769899965849543386289885441576542178591494905731061466603304775100437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18958769899965849543386289885441576542178591494905731061466603304775100437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18958769899965849543386289885441576542178591494905731061466603304775100437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH3)) = q11EdgeS005G016082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F00AtanDown ^ 2) 2 3 q11EdgeS005G016082F00AtanH3 q11EdgeS005G016082F00AtanH2 q11EdgeS005G016082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d55f8e78e56444d7 : q11EdgeS005G016082F00AtanH1 = N3.frac (9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanH1_exact : hsum (-q11EdgeS005G016082F00AtanDown ^ 2) 1 5 = q11EdgeS005G016082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge8 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (-3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F00AtanH1 = N3.frac (9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d55f8e78e56444d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F00AtanH2 = N3.frac (18958769899965849543386289885441576542178591494905731061466603304775100437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d38deb1214f11afd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3861260125961808827569 : Int) * (18958769899965849543386289885441576542178591494905731061466603304775100437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-73204742252023085953263539768809798992234902023823404144341995588329337008472734755535189547653 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH2) = N3.frac (-73204742252023085953263539768809798992234902023823404144341995588329337008472734755535189547653) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-73204742252023085953263539768809798992234902023823404144341995588329337008472734755535189547653 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH2)) = N3.frac (9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH2)) = q11EdgeS005G016082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F00AtanDown ^ 2) 1 4 q11EdgeS005G016082F00AtanH2 q11EdgeS005G016082F00AtanH1 q11EdgeS005G016082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_afa8b499cfc6e12a : q11EdgeS005G016082F00AtanH0 = N3.frac (8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanH0_exact : hsum (-q11EdgeS005G016082F00AtanDown ^ 2) 0 6 = q11EdgeS005G016082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge8 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (-3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G016082F00AtanH0 = N3.frac (8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_afa8b499cfc6e12a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G016082F00AtanH1 = N3.frac (9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d55f8e78e56444d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3861260125961808827569 : Int) * (9563768017469270449852400798613349155562935892202481085265162133453326066415901621793375788623227 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-36928196099802913904879905861062195208291770920757162205271872899335040801932260855276537886546427490349711729551345163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH1) = N3.frac (-36928196099802913904879905861062195208291770920757162205271872899335040801932260855276537886546427490349711729551345163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-36928196099802913904879905861062195208291770920757162205271872899335040801932260855276537886546427490349711729551345163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH1)) = N3.frac (8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G016082F00AtanDown ^ 2)) * q11EdgeS005G016082F00AtanH1)) = q11EdgeS005G016082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G016082F00AtanDown ^ 2) 0 5 q11EdgeS005G016082F00AtanH1 q11EdgeS005G016082F00AtanH0 q11EdgeS005G016082F00AtanH1_exact hBridge33
theorem q11EdgeS005G016082F00AtanP0_exact : (q11EdgeS005G016082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G016082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G016082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G016082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0bcbef922b82da53 : q11EdgeS005G016082F00AtanP1 = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanP1_exact : (q11EdgeS005G016082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G016082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G016082F00AtanP1 = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0bcbef922b82da53
  have hBridge2 : q11EdgeS005G016082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G016082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge10 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3861260125961808827569 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F00AtanP0 * (q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3861260125961808827569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3861260125961808827569 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F00AtanP0 * (q11EdgeS005G016082F00AtanDown ^ 2)) = q11EdgeS005G016082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00AtanDown ^ 2) 0 q11EdgeS005G016082F00AtanP0 q11EdgeS005G016082F00AtanP1 q11EdgeS005G016082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea6715b657a8584e : q11EdgeS005G016082F00AtanP2 = N3.frac (14909329760342603773455436993039654374449761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanP2_exact : (q11EdgeS005G016082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G016082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G016082F00AtanP2 = N3.frac (14909329760342603773455436993039654374449761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ea6715b657a8584e
  have hBridge2 : q11EdgeS005G016082F00AtanP1 = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0bcbef922b82da53
  have hBridge3 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge10 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3861260125961808827569 : Int) * (3861260125961808827569 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14909329760342603773455436993039654374449761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F00AtanP1 * (q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (14909329760342603773455436993039654374449761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14909329760342603773455436993039654374449761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14909329760342603773455436993039654374449761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F00AtanP1 * (q11EdgeS005G016082F00AtanDown ^ 2)) = q11EdgeS005G016082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00AtanDown ^ 2) 1 q11EdgeS005G016082F00AtanP1 q11EdgeS005G016082F00AtanP2 q11EdgeS005G016082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b5b663537709f3d : q11EdgeS005G016082F00AtanP3 = N3.frac (57568800508426627265752731812781809117988701752494631736902261009) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanP3_exact : (q11EdgeS005G016082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G016082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G016082F00AtanP3 = N3.frac (57568800508426627265752731812781809117988701752494631736902261009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b5b663537709f3d
  have hBridge2 : q11EdgeS005G016082F00AtanP2 = N3.frac (14909329760342603773455436993039654374449761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ea6715b657a8584e
  have hBridge3 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge10 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14909329760342603773455436993039654374449761 : Int) * (3861260125961808827569 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (57568800508426627265752731812781809117988701752494631736902261009 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F00AtanP2 * (q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (57568800508426627265752731812781809117988701752494631736902261009) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57568800508426627265752731812781809117988701752494631736902261009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (57568800508426627265752731812781809117988701752494631736902261009 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F00AtanP2 * (q11EdgeS005G016082F00AtanDown ^ 2)) = q11EdgeS005G016082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00AtanDown ^ 2) 2 q11EdgeS005G016082F00AtanP2 q11EdgeS005G016082F00AtanP3 q11EdgeS005G016082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9f6c2c4b70b908cc : q11EdgeS005G016082F00AtanP4 = N3.frac (222288113902637642871052266933847968043761754113608608022215468828230347858011512957121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanP4_exact : (q11EdgeS005G016082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G016082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G016082F00AtanP4 = N3.frac (222288113902637642871052266933847968043761754113608608022215468828230347858011512957121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f6c2c4b70b908cc
  have hBridge2 : q11EdgeS005G016082F00AtanP3 = N3.frac (57568800508426627265752731812781809117988701752494631736902261009) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0b5b663537709f3d
  have hBridge3 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge10 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57568800508426627265752731812781809117988701752494631736902261009 : Int) * (3861260125961808827569 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (222288113902637642871052266933847968043761754113608608022215468828230347858011512957121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F00AtanP3 * (q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (222288113902637642871052266933847968043761754113608608022215468828230347858011512957121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222288113902637642871052266933847968043761754113608608022215468828230347858011512957121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (222288113902637642871052266933847968043761754113608608022215468828230347858011512957121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F00AtanP3 * (q11EdgeS005G016082F00AtanDown ^ 2)) = q11EdgeS005G016082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00AtanDown ^ 2) 3 q11EdgeS005G016082F00AtanP3 q11EdgeS005G016082F00AtanP4 q11EdgeS005G016082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_085a8956f29037f3 : q11EdgeS005G016082F00AtanP5 = N3.frac (858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanP5_exact : (q11EdgeS005G016082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G016082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G016082F00AtanP5 = N3.frac (858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_085a8956f29037f3
  have hBridge2 : q11EdgeS005G016082F00AtanP4 = N3.frac (222288113902637642871052266933847968043761754113608608022215468828230347858011512957121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9f6c2c4b70b908cc
  have hBridge3 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge10 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222288113902637642871052266933847968043761754113608608022215468828230347858011512957121 : Int) * (3861260125961808827569 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F00AtanP4 * (q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F00AtanP4 * (q11EdgeS005G016082F00AtanDown ^ 2)) = q11EdgeS005G016082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00AtanDown ^ 2) 4 q11EdgeS005G016082F00AtanP4 q11EdgeS005G016082F00AtanP5 q11EdgeS005G016082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bece05006474da32 : q11EdgeS005G016082F00AtanP6 = N3.frac (3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanP6_exact : (q11EdgeS005G016082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G016082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G016082F00AtanP6 = N3.frac (3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bece05006474da32
  have hBridge2 : q11EdgeS005G016082F00AtanP5 = N3.frac (858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_085a8956f29037f3
  have hBridge3 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62139038663 : Int) * (62139038663 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3861260125961808827569 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G016082F00AtanDown ^ 2) = (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanDown) := pow_two q11EdgeS005G016082F00AtanDown
  have hBridge10 : (q11EdgeS005G016082F00AtanDown ^ 2) = N3.frac (3861260125961808827569) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (858312230687511532957204875408975683728615456784795109221308462054219464478594913894631235861117401179668849 : Int) * (3861260125961808827569 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G016082F00AtanP5 * (q11EdgeS005G016082F00AtanDown ^ 2)) = N3.frac (3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G016082F00AtanP5 * (q11EdgeS005G016082F00AtanDown ^ 2)) = q11EdgeS005G016082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G016082F00AtanDown ^ 2) 5 q11EdgeS005G016082F00AtanP5 q11EdgeS005G016082F00AtanP6 q11EdgeS005G016082F00AtanP5_exact hBridge19
def q11EdgeS005G016082F00AtanSeries : QI := ⟨((163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069 : Rat) / (3465 * 2 ^ 507)), ((163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS005G016082F00AtanShifted : QI := ⟨((104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629 : Rat) / (330448150634765625 * 2 ^ 507)), ((104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS005G016082F00AtanPositive : QI := ⟨((112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629 : Rat) / (330448150634765625 * 2 ^ 507)), ((112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS005G016082F00AtanValue : QI := ⟨((895819029117 : Rat) / 1099511627776), ((6998586165 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_64d931041be7a4ae : q11EdgeS005G016082F00AtanSeries.lo = N3.frac (163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d88fdb70292a94d8 : q11EdgeS005G016082F00AtanSeries.hi = N3.frac (163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanSeries_exact : atser q11EdgeS005G016082F00AtanRatio = q11EdgeS005G016082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G016082F00AtanRatio q11EdgeS005G016082F00AtanDown q11EdgeS005G016082F00AtanUp q11EdgeS005G016082F00AtanH0 q11EdgeS005G016082F00AtanP6 q11EdgeS005G016082F00AtanSeries
    q11EdgeS005G016082F00AtanDown_exact q11EdgeS005G016082F00AtanUp_exact q11EdgeS005G016082F00AtanH0_exact q11EdgeS005G016082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F00AtanDown = N3.frac (62139038663) (549755813888) := by simp only [q11EdgeS005G016082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G016082F00AtanUp = N3.frac (124278077327) (1099511627776) := by simp only [q11EdgeS005G016082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G016082F00AtanH0 = N3.frac (8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_afa8b499cfc6e12a
  have hBridge7 : q11EdgeS005G016082F00AtanP6 = N3.frac (3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bece05006474da32
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (62139038663 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G016082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (62139038663 : Int) * (8700860698012636796210120026746785602206191209697660290878941672426196219245289164331951146796732465014928111400888170997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (540663119315184405142277100213889104646462253677373653355566382835413287881707448063038072877029347245629912786505361150121938257011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanH0) = N3.frac (540663119315184405142277100213889104646462253677373653355566382835413287881707448063038072877029347245629912786505361150121938257011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62139038663 : Int) * (3314166791979021897970967047196005999344351806488039844397093335201065198630519805488724458639484435685870123091227638176361698081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (205939138422415120002941562597211562532438629554034202138075486680878609256485644845051088745952667727471020501562363284775114369727591905703 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanP6) = N3.frac (205939138422415120002941562597211562532438629554034202138075486680878609256485644845051088745952667727471020501562363284775114369727591905703) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (205939138422415120002941562597211562532438629554034202138075486680878609256485644845051088745952667727471020501562363284775114369727591905703 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15841472186339624615610889430554735579418356119541092472159652821606046865883511141927006826611743671343924653966335637290393413055968608131 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanP6) / (13 : Rat)) = N3.frac (15841472186339624615610889430554735579418356119541092472159652821606046865883511141927006826611743671343924653966335637290393413055968608131) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((540663119315184405142277100213889104646462253677373653355566382835413287881707448063038072877029347245629912786505361150121938257011 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (15841472186339624615610889430554735579418356119541092472159652821606046865883511141927006826611743671343924653966335637290393413055968608131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanH0) - ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanP6) / (13 : Rat))) = N3.frac (163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((540663119315184405142277100213889104646462253677373653355566382835413287881707448063038072877029347245629912786505361150121938257011 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (15841472186339624615610889430554735579418356119541092472159652821606046865883511141927006826611743671343924653966335637290393413055968608131 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (163405401163432728936479094408498029251684782837933363357609946656000198815075426155527070960314281931724925169239789349549424332837911836362034058601423899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanH0) + ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanP6) / (13 : Rat))) = N3.frac (163405401163432728936479094408498029251684782837933363357609946656000198815075426155527070960314281931724925169239789349549424332837911836362034058601423899) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((124278077327 : Int) * 549755813888 - (62139038663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G016082F00AtanUp - q11EdgeS005G016082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((163405401163432728936479094408498029251684782837933363357609946656000198815075426155527070960314281931724925169239789349549424332837911836362034058601423899 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanH0) + ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F00AtanUp - q11EdgeS005G016082F00AtanDown)) = N3.frac (163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G016082F00AtanSeries.lo = N3.frac (163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64d931041be7a4ae
  have hBridge52 : q11EdgeS005G016082F00AtanSeries.hi = N3.frac (163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d88fdb70292a94d8
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanH0) - ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanP6) / (13 : Rat))) = q11EdgeS005G016082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanH0) + ((q11EdgeS005G016082F00AtanDown * q11EdgeS005G016082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G016082F00AtanUp - q11EdgeS005G016082F00AtanDown)) = q11EdgeS005G016082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f912d30a0b4ca1da : q11EdgeS005G016082F00AtanShifted.lo = N3.frac (104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ae957d1f6e620b8 : q11EdgeS005G016082F00AtanShifted.hi = N3.frac (104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanShifted_exact : atanS q11EdgeS005G016082F00AtanReduced = q11EdgeS005G016082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G016082F00AtanReduced q11EdgeS005G016082F00AtanRatio q11EdgeS005G016082F00AtanIndex q11EdgeS005G016082F00AtanSeries q11EdgeS005G016082F00AtanShifted
    q11EdgeS005G016082F00AtanIndex_exact q11EdgeS005G016082F00AtanRatio_exact q11EdgeS005G016082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G016082F00AtanSeries.lo = N3.frac (163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64d931041be7a4ae
  have hBridge9 : q11EdgeS005G016082F00AtanSeries.hi = N3.frac (163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d88fdb70292a94d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((643501108793284386802 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (163405401163322947534227760809911845787931038520367994149701526885168132421021696250746498228100727774416505785597375951697437626871489410009556196147076069 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G016082F00AtanSeries.lo) = N3.frac (104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((643501108793284386803 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (163405401164753146261533405087421031497929084748262818016342139653769605414819312028941437155836359647437205403623187825664618906608996704004701772051899419 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G016082F00AtanSeries.hi) = N3.frac (104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G016082F00AtanShifted.lo = N3.frac (104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f912d30a0b4ca1da
  have hBridge21 : q11EdgeS005G016082F00AtanShifted.hi = N3.frac (104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ae957d1f6e620b8
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G016082F00AtanSeries.lo) = q11EdgeS005G016082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G016082F00AtanSeries.hi) = q11EdgeS005G016082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G016082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_59423aa6edfa10e3 : q11EdgeS005G016082F00AtanPositive.lo = N3.frac (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cdeda313ab657b6 : q11EdgeS005G016082F00AtanPositive.hi = N3.frac (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G016082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G016082F00AtanPositive_exact : atanP q11EdgeS005G016082F00AtanMagnitude = q11EdgeS005G016082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G016082F00AtanMagnitude q11EdgeS005G016082F00AtanReduced q11EdgeS005G016082F00AtanShifted q11EdgeS005G016082F00AtanPositive
    q11EdgeS005G016082F00AtanReduced_exact q11EdgeS005G016082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F00AtanMagnitude = N3.frac (62214589686597900743) (58666379885000000000) := by simp only [q11EdgeS005G016082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 58666379885000000000 < (62214589686597900743 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G016082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G016082F00AtanShifted.lo = N3.frac (104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f912d30a0b4ca1da
  have hBridge24 : q11EdgeS005G016082F00AtanShifted.hi = N3.frac (104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ae957d1f6e620b8
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (104680008905416705927174252740145968469555286031130765009097945632296842562740575346822780860602382328264927906154175632740756212670837578104259578773131439794704254188331 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F00AtanShifted.hi) = N3.frac (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (104680008905280311547676967042216273096765302651553910242001260427899403265137993830006361622596073474009010588823414973928543979901657019261681299895105007802458363708629 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F00AtanShifted.lo) = N3.frac (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G016082F00AtanPositive.lo = N3.frac (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59423aa6edfa10e3
  have hBridge46 : q11EdgeS005G016082F00AtanPositive.hi = N3.frac (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cdeda313ab657b6
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G016082F00AtanShifted.hi) = q11EdgeS005G016082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G016082F00AtanShifted.lo) = q11EdgeS005G016082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G016082F00AtanValue_exact : atanI q11EdgeS005G016082F00AtanArgument = q11EdgeS005G016082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G016082F00AtanArgument q11EdgeS005G016082F00AtanMagnitude q11EdgeS005G016082F00AtanPositive q11EdgeS005G016082F00AtanValue
    q11EdgeS005G016082F00AtanMagnitude_exact q11EdgeS005G016082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F00AtanArgument = N3.frac (62214589686597900743) (58666379885000000000) := by simp only [q11EdgeS005G016082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (58666379885000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 58666379885000000000 ≤ (62214589686597900743 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G016082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G016082F00AtanPositive.lo = N3.frac (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59423aa6edfa10e3
  have hBridge10 : q11EdgeS005G016082F00AtanPositive.hi = N3.frac (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cdeda313ab657b6
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (895819029117 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130524804300515720746900093032710196166699812007776332257616258656156805464611516479798842507368206896744792899107765301517617529474092403627337722249869036799679323439104 rfl
  have hInt13 : (112805840126100880930294277794948292882321148895363437194625971948388039068350748764961755156711764226410147458158597564470680981775264579789969049331350833187237975868629 : Int) * 1099511627776 < ((895819029117 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7930987403099166699336507303076315825862012815700468225289070817147681895522728303776973775703789008135851149988861237141291087853701626277244163702130963200320676560895 rfl
  have hBridge14 : (rdn q11EdgeS005G016082F00AtanPositive.lo) = N3.frac (895819029117) 1099511627776 := root129_rdn_cert (895819029117 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((895819029120 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3580427875012788714112490102460097050254301356479432032579058856370436993388288831737526300898822901937373223674757990908322172631184319106076614431718945102284367855615 rfl
  have hInt17 : (112805840126237275310483842451396062692342315276619224521685466276902862368367856929144696831518744304583943856904718202807296434789928271325841871296016235329006775778091 : Int) * 1099511627776 ≤ (895819029120 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134875363828602098732124110233326414942307523466997368450326270616934050366745955951838289982173173002943270825421868547750586444696609710798505271520281054897715632144384 rfl
  have hBridge18 : (rup q11EdgeS005G016082F00AtanPositive.hi) = N3.frac (895819029120) 1099511627776 := root129_rup_cert (895819029120 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G016082F00AtanValue.lo = N3.frac (895819029117) (1099511627776) := by simp only [q11EdgeS005G016082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G016082F00AtanValue.hi = N3.frac (6998586165) (8589934592) := by simp only [q11EdgeS005G016082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (895819029117 : Int) * 1099511627776 = (895819029117 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G016082F00AtanPositive.lo) = q11EdgeS005G016082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (895819029120 : Int) * 8589934592 = (6998586165 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G016082F00AtanPositive.hi) = q11EdgeS005G016082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G016082F00 : EV := ⟨⟨((58214656941 : Rat) / 274877906944), ((116429313885 : Rat) / 549755813888)⟩, ⟨((464550190819 : Rat) / 1099511627776), ((116137547705 : Rat) / 274877906944)⟩, ⟨((895819029117 : Rat) / 1099511627776), ((6998586165 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS005G016082F00AtU_exact : edge q11EdgeS005G016082F00U q11EdgeS005G016082Y = q11EdgeS005G016082F00 := by
  refine q11Edge082_exact q11EdgeS005G016082F00U q11EdgeS005G016082Y q11EdgeS005G016082F00LogArgument q11EdgeS005G016082F00AtanArgument q11EdgeS005G016082F00LogValue q11EdgeS005G016082F00AtanValue q11EdgeS005G016082F00
    q11EdgeS005G016082F00LogArgument_exact q11EdgeS005G016082F00AtanArgument_exact q11EdgeS005G016082F00LogValue_exact q11EdgeS005G016082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G016082F00U = N3.frac (186643769059793702229) (168135417552297605000) := by simp only [q11EdgeS005G016082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (168135417552297605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168135417552297605000 ≤ (186643769059793702229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G016082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33627083510459521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33627083510459521 ≤ (35199827931000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G016082F00LogValue.lo = N3.frac (464550190819) (549755813888) := by simp only [q11EdgeS005G016082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G016082F00LogValue.hi = N3.frac (116137547705) (137438953472) := by simp only [q11EdgeS005G016082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (464550190819 : Int) * (1099511627776 : Int) = (464550190819 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.lo) = N3.frac (464550190819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (116137547705 : Int) * (274877906944 : Int) = (116137547705 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.hi) = N3.frac (116137547705) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G016082F00AtanValue.lo = N3.frac (895819029117) (1099511627776) := by simp only [q11EdgeS005G016082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G016082F00AtanValue.hi = N3.frac (6998586165) (8589934592) := by simp only [q11EdgeS005G016082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((464550190819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-634961436957 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.lo) - (1 : Rat)) = N3.frac (-634961436957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (186643769059793702229 : Int) * (-634961436957 : Int) * (184866846639724181282336276480000 : Int) = (-118511595801277066021304813877153 : Int) * 168135417552297605000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.lo) - (1 : Rat))) = N3.frac (-118511595801277066021304813877153) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35199827931000000 : Int) * (895819029117 : Int) * (577708895749138066507300864 : Int) = (492698057534904357295734375 : Int) * 33627083510459521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G016082Y * q11EdgeS005G016082F00AtanValue.lo) = N3.frac (492698057534904357295734375) (577708895749138066507300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (577708895749138066507300864 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (184866846639724181282336276480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-118511595801277066021304813877153 : Int) * 577708895749138066507300864 + (492698057534904357295734375 : Int) * 184866846639724181282336276480000) * (184866846639724181282336276480000 : Int) = (39151782609892328313330186122847 : Int) * 184866846639724181282336276480000 * 577708895749138066507300864 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F00AtanValue.lo)) = N3.frac (39151782609892328313330186122847) (184866846639724181282336276480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((116137547705 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158740359239 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.hi) - (1 : Rat)) = N3.frac (-158740359239) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1593679712411415355882209280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (186643769059793702229 : Int) * (-158740359239 : Int) * (1593679712411415355882209280000 : Int) = (-1021651687940434674588319139439 : Int) * 168135417552297605000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.hi) - (1 : Rat))) = N3.frac (-1021651687940434674588319139439) (1593679712411415355882209280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4513350748040141144588288 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (35199827931000000 : Int) * (6998586165 : Int) * (4513350748040141144588288 : Int) = (3849203574504330853359375 : Int) * 33627083510459521 * 8589934592 := by decide +kernel
  have hBridge72 : (q11EdgeS005G016082Y * q11EdgeS005G016082F00AtanValue.hi) = N3.frac (3849203574504330853359375) (4513350748040141144588288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1593679712411415355882209280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4513350748040141144588288 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (46216711659931045320584069120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1021651687940434674588319139439 : Int) * 4513350748040141144588288 + (3849203574504330853359375 : Int) * 1593679712411415355882209280000) * (46216711659931045320584069120000 : Int) = (9787945652651742375338744956269 : Int) * 1593679712411415355882209280000 * 4513350748040141144588288 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F00AtanValue.hi)) = N3.frac (9787945652651742375338744956269) (46216711659931045320584069120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (184866846639724181282336276480000 : Nat) := by decide +kernel
  have hInt79 : (232858627764 : Int) * 184866846639724181282336276480000 ≤ (39151782609892328313330186122847 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (39151782609892328313330186122847 : Int) * 1099511627776 < ((232858627764 : Int)+1) * 184866846639724181282336276480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F00AtanValue.lo))) = N3.frac (232858627764) 1099511627776 := root129_rdn_cert (232858627764 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (46216711659931045320584069120000 : Nat) := by decide +kernel
  have hInt83 : ((232858627770 : Int)-1) * 46216711659931045320584069120000 < (9787945652651742375338744956269 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (9787945652651742375338744956269 : Int) * 1099511627776 ≤ (232858627770 : Int) * 46216711659931045320584069120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F00AtanValue.hi))) = N3.frac (232858627770) 1099511627776 := root129_rup_cert (232858627770 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G016082F00.g.lo = N3.frac (58214656941) (274877906944) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (232858627764 : Int) * 274877906944 = (58214656941 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F00AtanValue.lo))) = q11EdgeS005G016082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G016082F00.g.hi = N3.frac (116429313885) (549755813888) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (232858627770 : Int) * 549755813888 = (116429313885 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G016082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G016082Y * q11EdgeS005G016082F00AtanValue.hi))) = q11EdgeS005G016082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G016082F00.l.lo = N3.frac (464550190819) (1099511627776) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (464550190819 : Int) * 1099511627776 = (464550190819 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.lo) = q11EdgeS005G016082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G016082F00.l.hi = N3.frac (116137547705) (274877906944) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (116137547705 : Int) * 274877906944 = (116137547705 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G016082F00LogValue.hi) = q11EdgeS005G016082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G016082F00.a.lo = N3.frac (895819029117) (1099511627776) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (895819029117 : Int) * 1099511627776 = (895819029117 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G016082F00AtanValue.lo = q11EdgeS005G016082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G016082F00.a.hi = N3.frac (6998586165) (8589934592) := by simp only [q11EdgeS005G016082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (6998586165 : Int) * 8589934592 = (6998586165 : Int) * 8589934592 := by decide +kernel
  have hBridge115 : q11EdgeS005G016082F00AtanValue.hi = q11EdgeS005G016082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G016082F00_exact : edge (q11EdgeS005G016082X + frequencyEdge 0) q11EdgeS005G016082Y = q11EdgeS005G016082F00 := by
  rw [q11EdgeS005G016082F00U_exact]
  exact q11EdgeS005G016082F00AtU_exact

end Li2Lean.P0.Q11Data
end
