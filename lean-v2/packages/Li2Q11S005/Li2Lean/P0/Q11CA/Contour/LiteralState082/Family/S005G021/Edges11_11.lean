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

def q11EdgeS005G021082F02U : Rat := ((73853502214278818851661 : Rat) / 25989659636683470445000)
def q11EdgeS005G021082F02LogArgument : Rat := ((6004699159818145335956101442106949558722458921 : Rat) / 675462408030653980970098047889188498025000000)
def q11EdgeS005G021082F02AtanArgument : Rat := ((73853502214278818851661 : Rat) / 23459739352850000000000)
theorem q11EdgeS005G021082F02U_exact : q11EdgeS005G021082X + frequencyEdge 2 = q11EdgeS005G021082F02U := by
  have hBridge1 : q11EdgeS005G021082X = N3.frac (8879353122570142739161) (25989659636683470445000) := by simp only [q11EdgeS005G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((8879353122570142739161 : Int) * 2 + (5 : Int) * 25989659636683470445000) * (25989659636683470445000 : Int) = (73853502214278818851661 : Int) * 25989659636683470445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082X + frequencyEdge 2) = N3.frac (73853502214278818851661) (25989659636683470445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G021082F02U = N3.frac (73853502214278818851661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (73853502214278818851661 : Int) * 25989659636683470445000 = (73853502214278818851661 : Int) * 25989659636683470445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G021082X + frequencyEdge 2) = q11EdgeS005G021082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G021082F02LogArgument_exact : q11EdgeS005G021082F02U ^ 2 + q11EdgeS005G021082Y ^ 2 = q11EdgeS005G021082F02LogArgument := by
  have hBridge1 : q11EdgeS005G021082F02U = N3.frac (73853502214278818851661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (73853502214278818851661 : Int) * (73853502214278818851661 : Int) * (675462408030653980970098047889188498025000000 : Int) = (5454339789314486399152978942106949558722458921 : Int) * 25989659636683470445000 * 25989659636683470445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F02U * q11EdgeS005G021082F02U) = N3.frac (5454339789314486399152978942106949558722458921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02U ^ 2) = (q11EdgeS005G021082F02U * q11EdgeS005G021082F02U) := pow_two q11EdgeS005G021082F02U
  have hBridge8 : (q11EdgeS005G021082F02U ^ 2) = N3.frac (5454339789314486399152978942106949558722458921) (675462408030653980970098047889188498025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4691947870570000000 : Int) * (4691947870570000000 : Int) * (27018496321226159238803921915567539921 : Int) = (22014374820146357472124900000000000000 : Int) * 5197931927336694089 * 5197931927336694089 := by decide +kernel
  have hBridge14 : (q11EdgeS005G021082Y * q11EdgeS005G021082Y) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G021082Y ^ 2) = (q11EdgeS005G021082Y * q11EdgeS005G021082Y) := pow_two q11EdgeS005G021082Y
  have hBridge16 : (q11EdgeS005G021082Y ^ 2) = N3.frac (22014374820146357472124900000000000000) (27018496321226159238803921915567539921) := hBridge15.trans hBridge14
  have hInt17 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27018496321226159238803921915567539921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((5454339789314486399152978942106949558722458921 : Int) * 27018496321226159238803921915567539921 + (22014374820146357472124900000000000000 : Int) * 675462408030653980970098047889188498025000000) * (675462408030653980970098047889188498025000000 : Int) = (6004699159818145335956101442106949558722458921 : Int) * 675462408030653980970098047889188498025000000 * 27018496321226159238803921915567539921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G021082F02U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = N3.frac (6004699159818145335956101442106949558722458921) (675462408030653980970098047889188498025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G021082F02LogArgument = N3.frac (6004699159818145335956101442106949558722458921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6004699159818145335956101442106949558722458921 : Int) * 675462408030653980970098047889188498025000000 = (6004699159818145335956101442106949558722458921 : Int) * 675462408030653980970098047889188498025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G021082F02U ^ 2) + (q11EdgeS005G021082Y ^ 2)) = q11EdgeS005G021082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G021082F02AtanArgument_exact : q11EdgeS005G021082F02U / q11EdgeS005G021082Y = q11EdgeS005G021082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G021082F02U = N3.frac (73853502214278818851661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082Y = N3.frac (4691947870570000000) (5197931927336694089) := by simp only [q11EdgeS005G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4691947870570000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (73853502214278818851661 : Int) * 5197931927336694089 * (23459739352850000000000 : Int) = (73853502214278818851661 : Int) * 25989659636683470445000 * (4691947870570000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F02U / q11EdgeS005G021082Y) = N3.frac (73853502214278818851661) (23459739352850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G021082F02AtanArgument = N3.frac (73853502214278818851661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (73853502214278818851661 : Int) * 23459739352850000000000 = (73853502214278818851661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F02U / q11EdgeS005G021082Y) = q11EdgeS005G021082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G021082F02LogK : Int := 3
def q11EdgeS005G021082F02LogDown : Rat := ((1221799405307 : Rat) / 1099511627776)
def q11EdgeS005G021082F02LogUp : Rat := ((305449851327 : Rat) / 274877906944)
def q11EdgeS005G021082F02LogY : Rat := ((122287777531 : Rat) / 2321311033083)
theorem q11EdgeS005G021082F02LogK_exact : logRed q11EdgeS005G021082F02LogArgument = q11EdgeS005G021082F02LogK := by
  have hBridge1 : q11EdgeS005G021082F02LogArgument = N3.frac (6004699159818145335956101442106949558722458921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (675462408030653980970098047889188498025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (188902757537404917503478773214010766492579481 : Int) * 6004699159818145335956101442106949558722458921 + (-1679300307443177340428150858475705595283892494 : Int) * 675462408030653980970098047889188498025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G021082F02LogArgument.num = (6004699159818145335956101442106949558722458921 : Int) ∧ q11EdgeS005G021082F02LogArgument.den = (675462408030653980970098047889188498025000000 : Nat) := N3.canonical hInt2 (188902757537404917503478773214010766492579481) (-1679300307443177340428150858475705595283892494) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 6004699159818145335956101442106949558722458921 := by decide +kernel
  have hInt6 : (6004699159818145335956101442106949558722458921 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6004699159818145335956101442106949558722458921 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 675462408030653980970098047889188498025000000 := by decide +kernel
  have hInt9 : (675462408030653980970098047889188498025000000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 675462408030653980970098047889188498025000000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10807398528490463695521568766227015968400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6004699159818145335956101442106949558722458921 : Int) * 1 * (10807398528490463695521568766227015968400000000 : Int) = (6004699159818145335956101442106949558722458921 : Int) * 675462408030653980970098047889188498025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F02LogArgument / pow2z (4 : Int)) = N3.frac (6004699159818145335956101442106949558722458921) (10807398528490463695521568766227015968400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10807398528490463695521568766227015968400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6004699159818145335956101442106949558722458921 : Int) * 3 ≤ (4 : Int) * 10807398528490463695521568766227015968400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G021082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (10807398528490463695521568766227015968400000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (6004699159818145335956101442106949558722458921 : Int) * 3 < (2 : Int) * 10807398528490463695521568766227015968400000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G021082F02LogArgument / pow2z (4 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 148 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G021082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G021082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6004699159818145335956101442106949558722458921 : Int) - (Nat.log2 675462408030653980970098047889188498025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G021082F02LogArgument 4 he hBridge42 hBridge46
theorem q11EdgeS005G021082F02LogDown_exact : rdn (q11EdgeS005G021082F02LogArgument / pow2z q11EdgeS005G021082F02LogK) = q11EdgeS005G021082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogArgument = N3.frac (6004699159818145335956101442106949558722458921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5403699264245231847760784383113507984200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6004699159818145335956101442106949558722458921 : Int) * 1 * (5403699264245231847760784383113507984200000000 : Int) = (6004699159818145335956101442106949558722458921 : Int) * 675462408030653980970098047889188498025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F02LogArgument / pow2z q11EdgeS005G021082F02LogK) = N3.frac (6004699159818145335956101442106949558722458921) (5403699264245231847760784383113507984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5403699264245231847760784383113507984200000000 : Nat) := by decide +kernel
  have hInt17 : (1221799405307 : Int) * 5403699264245231847760784383113507984200000000 ≤ (6004699159818145335956101442106949558722458921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6004699159818145335956101442106949558722458921 : Int) * 1099511627776 < ((1221799405307 : Int)+1) * 5403699264245231847760784383113507984200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G021082F02LogArgument / pow2z q11EdgeS005G021082F02LogK)) = N3.frac (1221799405307) 1099511627776 := root129_rdn_cert (1221799405307 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F02LogDown = N3.frac (1221799405307) (1099511627776) := by simp only [q11EdgeS005G021082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1221799405307 : Int) * 1099511627776 = (1221799405307 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G021082F02LogArgument / pow2z q11EdgeS005G021082F02LogK)) = q11EdgeS005G021082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F02LogUp_exact : rup (q11EdgeS005G021082F02LogArgument / pow2z q11EdgeS005G021082F02LogK) = q11EdgeS005G021082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G021082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G021082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G021082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogArgument = N3.frac (6004699159818145335956101442106949558722458921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (675462408030653980970098047889188498025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5403699264245231847760784383113507984200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6004699159818145335956101442106949558722458921 : Int) * 1 * (5403699264245231847760784383113507984200000000 : Int) = (6004699159818145335956101442106949558722458921 : Int) * 675462408030653980970098047889188498025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F02LogArgument / pow2z q11EdgeS005G021082F02LogK) = N3.frac (6004699159818145335956101442106949558722458921) (5403699264245231847760784383113507984200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5403699264245231847760784383113507984200000000 : Nat) := by decide +kernel
  have hInt17 : ((1221799405308 : Int)-1) * 5403699264245231847760784383113507984200000000 < (6004699159818145335956101442106949558722458921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6004699159818145335956101442106949558722458921 : Int) * 1099511627776 ≤ (1221799405308 : Int) * 5403699264245231847760784383113507984200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G021082F02LogArgument / pow2z q11EdgeS005G021082F02LogK)) = N3.frac (1221799405308) 1099511627776 := root129_rup_cert (1221799405308 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G021082F02LogUp = N3.frac (305449851327) (274877906944) := by simp only [q11EdgeS005G021082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1221799405308 : Int) * 274877906944 = (305449851327 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G021082F02LogArgument / pow2z q11EdgeS005G021082F02LogK)) = q11EdgeS005G021082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G021082F02LogY_exact : logCoordinate q11EdgeS005G021082F02LogDown = q11EdgeS005G021082F02LogY := by
  have hBridge1 : q11EdgeS005G021082F02LogDown = N3.frac (1221799405307) (1099511627776) := by simp only [q11EdgeS005G021082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1221799405307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (122287777531 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G021082F02LogDown - (1 : Rat)) = N3.frac (122287777531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1221799405307 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2321311033083 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G021082F02LogDown + (1 : Rat)) = N3.frac (2321311033083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (122287777531 : Int) * 1099511627776 * (2321311033083 : Int) = (122287777531 : Int) * 1099511627776 * (2321311033083 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G021082F02LogDown - (1 : Rat)) / (q11EdgeS005G021082F02LogDown + (1 : Rat))) = N3.frac (122287777531) (2321311033083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G021082F02LogDown = ((q11EdgeS005G021082F02LogDown - (1 : Rat)) / (q11EdgeS005G021082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G021082F02LogDown = N3.frac (122287777531) (2321311033083) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (122287777531 : Int) * 2321311033083 = (122287777531 : Int) * 2321311033083 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G021082F02LogDown = q11EdgeS005G021082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G021082F02LogH0 : Rat := ((83363709349112946273924787924155990976558550949459878745761517552022191113827072390578569526248336668692226095819608122781948 : Rat) / 83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565)
def q11EdgeS005G021082F02LogH1 : Rat := ((5160726677665570470211297769950639487854103931426285511368197629812013120211740508640455328796317503 : Rat) / 15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085)
def q11EdgeS005G021082F02LogH2 : Rat := ((574821967107546640389134513692015925034413778554062764770750008159277416928 : Rat) / 2868411455756375393999617599811145402649091743740552729936133649736612601765)
def q11EdgeS005G021082F02LogH3 : Rat := ((15242116523212712255406749649854448835798944775915 : Rat) / 106464488717485731784445001692483286983113350255177)
def q11EdgeS005G021082F02LogH4 : Rat := ((2200293434823805705979164 : Rat) / 19757778011813837308444593)
def q11EdgeS005G021082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F02LogP1 : Rat := ((14954300533471348455961 : Rat) / 5388484912312864720484889)
def q11EdgeS005G021082F02LogP2 : Rat := ((223631104445381457021634788021362818756433521 : Rat) / 29035769650223381395757727734313623722667277342321)
def q11EdgeS005G021082F02LogP3 : Rat := ((3344246744508354767912133376064016055021629103173186323258492668681 : Rat) / 156458806677620476036342778171517021962677731476757421632880017258360687369)
def q11EdgeS005G021082F02LogP4 : Rat := ((50010870875461110068118121318761001308255773547138251523452289751077323848636027692457441 : Rat) / 843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041)
def q11EdgeS005G021082F02LogP5 : Rat := ((747877593012274801680844026498616852780225086724525515245357921530386554108291641876693623754832305581055255801 : Rat) / 4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449)
def q11EdgeS005G021082F02LogP6 : Rat := ((11183986288154729091032480012050625444695495768924635481507398012278879244183806940258503224580651316585087564975457759687825238279761 : Rat) / 24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161)
theorem q11EdgeS005G021082F02LogH6_exact : hsum (q11EdgeS005G021082F02LogY ^ 2) 6 0 = q11EdgeS005G021082F02LogH6 := by
  have hBridge1 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge8 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G021082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G021082F02LogH5_exact : hsum (q11EdgeS005G021082F02LogY ^ 2) 5 1 = q11EdgeS005G021082F02LogH5 := by
  have hBridge1 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge8 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14954300533471348455961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5388484912312864720484889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH6)) = q11EdgeS005G021082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 5 0 q11EdgeS005G021082F02LogH6 q11EdgeS005G021082F02LogH5 q11EdgeS005G021082F02LogH6_exact hBridge32
theorem q11EdgeS005G021082F02LogH4_exact : hsum (q11EdgeS005G021082F02LogY ^ 2) 4 2 = q11EdgeS005G021082F02LogH4 := by
  have hBridge1 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge8 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogH4 = N3.frac (2200293434823805705979164) (19757778011813837308444593) := by simp only [q11EdgeS005G021082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59273334035441511925333779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14954300533471348455961 : Int) * (1 : Int) * (59273334035441511925333779 : Int) = (14954300533471348455961 : Int) * 5388484912312864720484889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH5) = N3.frac (14954300533471348455961) (59273334035441511925333779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59273334035441511925333779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19757778011813837308444593 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59273334035441511925333779 + (14954300533471348455961 : Int) * 9) * (19757778011813837308444593 : Int) = (2200293434823805705979164 : Int) * 9 * 59273334035441511925333779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH5)) = N3.frac (2200293434823805705979164) (19757778011813837308444593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19757778011813837308444593 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19757778011813837308444593 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2200293434823805705979164 : Int) * 19757778011813837308444593 = (2200293434823805705979164 : Int) * 19757778011813837308444593 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH5)) = q11EdgeS005G021082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 4 1 q11EdgeS005G021082F02LogH5 q11EdgeS005G021082F02LogH4 q11EdgeS005G021082F02LogH5_exact hBridge32
theorem q11EdgeS005G021082F02LogH3_exact : hsum (q11EdgeS005G021082F02LogY ^ 2) 3 3 = q11EdgeS005G021082F02LogH3 := by
  have hBridge1 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge8 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogH3 = N3.frac (15242116523212712255406749649854448835798944775915) (106464488717485731784445001692483286983113350255177) := by simp only [q11EdgeS005G021082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F02LogH4 = N3.frac (2200293434823805705979164) (19757778011813837308444593) := by simp only [q11EdgeS005G021082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19757778011813837308444593 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (106464488717485731784445001692483286983113350255177 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14954300533471348455961 : Int) * (2200293434823805705979164 : Int) * (106464488717485731784445001692483286983113350255177 : Int) = (32903849286179143343177979499693552497037596604 : Int) * 5388484912312864720484889 * 19757778011813837308444593 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH4) = N3.frac (32903849286179143343177979499693552497037596604) (106464488717485731784445001692483286983113350255177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (106464488717485731784445001692483286983113350255177 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (106464488717485731784445001692483286983113350255177 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 106464488717485731784445001692483286983113350255177 + (32903849286179143343177979499693552497037596604 : Int) * 7) * (106464488717485731784445001692483286983113350255177 : Int) = (15242116523212712255406749649854448835798944775915 : Int) * 7 * 106464488717485731784445001692483286983113350255177 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH4)) = N3.frac (15242116523212712255406749649854448835798944775915) (106464488717485731784445001692483286983113350255177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106464488717485731784445001692483286983113350255177 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (106464488717485731784445001692483286983113350255177 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15242116523212712255406749649854448835798944775915 : Int) * 106464488717485731784445001692483286983113350255177 = (15242116523212712255406749649854448835798944775915 : Int) * 106464488717485731784445001692483286983113350255177 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH4)) = q11EdgeS005G021082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 3 2 q11EdgeS005G021082F02LogH4 q11EdgeS005G021082F02LogH3 q11EdgeS005G021082F02LogH4_exact hBridge32
theorem q11EdgeS005G021082F02LogH2_exact : hsum (q11EdgeS005G021082F02LogY ^ 2) 2 4 = q11EdgeS005G021082F02LogH2 := by
  have hBridge1 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge8 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogH2 = N3.frac (574821967107546640389134513692015925034413778554062764770750008159277416928) (2868411455756375393999617599811145402649091743740552729936133649736612601765) := by simp only [q11EdgeS005G021082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F02LogH3 = N3.frac (15242116523212712255406749649854448835798944775915) (106464488717485731784445001692483286983113350255177) := by simp only [q11EdgeS005G021082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106464488717485731784445001692483286983113350255177 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (573682291151275078799923519962229080529818348748110545987226729947322520353 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14954300533471348455961 : Int) * (15242116523212712255406749649854448835798944775915 : Int) * (573682291151275078799923519962229080529818348748110545987226729947322520353 : Int) = (227935191254312317842198745957368900919085961190443756704655642390979315 : Int) * 5388484912312864720484889 * 106464488717485731784445001692483286983113350255177 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH3) = N3.frac (227935191254312317842198745957368900919085961190443756704655642390979315) (573682291151275078799923519962229080529818348748110545987226729947322520353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (573682291151275078799923519962229080529818348748110545987226729947322520353 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2868411455756375393999617599811145402649091743740552729936133649736612601765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 573682291151275078799923519962229080529818348748110545987226729947322520353 + (227935191254312317842198745957368900919085961190443756704655642390979315 : Int) * 5) * (2868411455756375393999617599811145402649091743740552729936133649736612601765 : Int) = (574821967107546640389134513692015925034413778554062764770750008159277416928 : Int) * 5 * 573682291151275078799923519962229080529818348748110545987226729947322520353 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH3)) = N3.frac (574821967107546640389134513692015925034413778554062764770750008159277416928) (2868411455756375393999617599811145402649091743740552729936133649736612601765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2868411455756375393999617599811145402649091743740552729936133649736612601765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2868411455756375393999617599811145402649091743740552729936133649736612601765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (574821967107546640389134513692015925034413778554062764770750008159277416928 : Int) * 2868411455756375393999617599811145402649091743740552729936133649736612601765 = (574821967107546640389134513692015925034413778554062764770750008159277416928 : Int) * 2868411455756375393999617599811145402649091743740552729936133649736612601765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH3)) = q11EdgeS005G021082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 2 3 q11EdgeS005G021082F02LogH3 q11EdgeS005G021082F02LogH2 q11EdgeS005G021082F02LogH3_exact hBridge32
theorem q11EdgeS005G021082F02LogH1_exact : hsum (q11EdgeS005G021082F02LogY ^ 2) 1 5 = q11EdgeS005G021082F02LogH1 := by
  have hBridge1 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge8 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogH1 = N3.frac (5160726677665570470211297769950639487854103931426285511368197629812013120211740508640455328796317503) (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085) := by simp only [q11EdgeS005G021082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F02LogH2 = N3.frac (574821967107546640389134513692015925034413778554062764770750008159277416928) (2868411455756375393999617599811145402649091743740552729936133649736612601765) := by simp only [q11EdgeS005G021082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2868411455756375393999617599811145402649091743740552729936133649736612601765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14954300533471348455961 : Int) * (574821967107546640389134513692015925034413778554062764770750008159277416928 : Int) * (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 : Int) = (8596060449367434639342200423691421018816488331731958832836921729164212387343057184850469243907808 : Int) * 5388484912312864720484889 * 2868411455756375393999617599811145402649091743740552729936133649736612601765 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH2) = N3.frac (8596060449367434639342200423691421018816488331731958832836921729164212387343057184850469243907808) (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 + (8596060449367434639342200423691421018816488331731958832836921729164212387343057184850469243907808 : Int) * 3) * (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 : Int) = (5160726677665570470211297769950639487854103931426285511368197629812013120211740508640455328796317503 : Int) * 3 * 15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH2)) = N3.frac (5160726677665570470211297769950639487854103931426285511368197629812013120211740508640455328796317503) (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5160726677665570470211297769950639487854103931426285511368197629812013120211740508640455328796317503 : Int) * 15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 = (5160726677665570470211297769950639487854103931426285511368197629812013120211740508640455328796317503 : Int) * 15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH2)) = q11EdgeS005G021082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 1 4 q11EdgeS005G021082F02LogH2 q11EdgeS005G021082F02LogH1 q11EdgeS005G021082F02LogH2_exact hBridge32
theorem q11EdgeS005G021082F02LogH0_exact : hsum (q11EdgeS005G021082F02LogY ^ 2) 0 6 = q11EdgeS005G021082F02LogH0 := by
  have hBridge1 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge6 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge8 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G021082F02LogH0 = N3.frac (83363709349112946273924787924155990976558550949459878745761517552022191113827072390578569526248336668692226095819608122781948) (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565) := by simp only [q11EdgeS005G021082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G021082F02LogH1 = N3.frac (5160726677665570470211297769950639487854103931426285511368197629812013120211740508640455328796317503) (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085) := by simp only [q11EdgeS005G021082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14954300533471348455961 : Int) * (5160726677665570470211297769950639487854103931426285511368197629812013120211740508640455328796317503 : Int) * (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 : Int) = (77175057708914060229584278848858891426191709953750084574178614875020069758756816408120529998913536482078267934701768985383 : Int) * 5388484912312864720484889 * 15456391851648609106715866708580844200505862329283660657606082124248546723473192354366814578657229085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH1) = N3.frac (77175057708914060229584278848858891426191709953750084574178614875020069758756816408120529998913536482078267934701768985383) (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 + (77175057708914060229584278848858891426191709953750084574178614875020069758756816408120529998913536482078267934701768985383 : Int) * 1) * (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 : Int) = (83363709349112946273924787924155990976558550949459878745761517552022191113827072390578569526248336668692226095819608122781948 : Int) * 1 * 83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH1)) = N3.frac (83363709349112946273924787924155990976558550949459878745761517552022191113827072390578569526248336668692226095819608122781948) (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (83363709349112946273924787924155990976558550949459878745761517552022191113827072390578569526248336668692226095819608122781948 : Int) * 83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 = (83363709349112946273924787924155990976558550949459878745761517552022191113827072390578569526248336668692226095819608122781948 : Int) * 83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G021082F02LogY ^ 2) * q11EdgeS005G021082F02LogH1)) = q11EdgeS005G021082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 0 5 q11EdgeS005G021082F02LogH1 q11EdgeS005G021082F02LogH0 q11EdgeS005G021082F02LogH1_exact hBridge32
theorem q11EdgeS005G021082F02LogP0_exact : (q11EdgeS005G021082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F02LogP0 := by
  have hBridge1 : q11EdgeS005G021082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G021082F02LogP1_exact : (q11EdgeS005G021082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F02LogP1 := by
  have hBridge1 : q11EdgeS005G021082F02LogP1 = N3.frac (14954300533471348455961) (5388484912312864720484889) := by simp only [q11EdgeS005G021082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge10 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14954300533471348455961 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 1 * 5388484912312864720484889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F02LogP0 * (q11EdgeS005G021082F02LogY ^ 2)) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14954300533471348455961 : Int) * 5388484912312864720484889 = (14954300533471348455961 : Int) * 5388484912312864720484889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F02LogP0 * (q11EdgeS005G021082F02LogY ^ 2)) = q11EdgeS005G021082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 0 q11EdgeS005G021082F02LogP0 q11EdgeS005G021082F02LogP1 q11EdgeS005G021082F02LogP0_exact hBridge19
theorem q11EdgeS005G021082F02LogP2_exact : (q11EdgeS005G021082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F02LogP2 := by
  have hBridge1 : q11EdgeS005G021082F02LogP2 = N3.frac (223631104445381457021634788021362818756433521) (29035769650223381395757727734313623722667277342321) := by simp only [q11EdgeS005G021082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F02LogP1 = N3.frac (14954300533471348455961) (5388484912312864720484889) := by simp only [q11EdgeS005G021082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge10 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge9.trans hBridge8
  have hInt11 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29035769650223381395757727734313623722667277342321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14954300533471348455961 : Int) * (14954300533471348455961 : Int) * (29035769650223381395757727734313623722667277342321 : Int) = (223631104445381457021634788021362818756433521 : Int) * 5388484912312864720484889 * 5388484912312864720484889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F02LogP1 * (q11EdgeS005G021082F02LogY ^ 2)) = N3.frac (223631104445381457021634788021362818756433521) (29035769650223381395757727734313623722667277342321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29035769650223381395757727734313623722667277342321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29035769650223381395757727734313623722667277342321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (223631104445381457021634788021362818756433521 : Int) * 29035769650223381395757727734313623722667277342321 = (223631104445381457021634788021362818756433521 : Int) * 29035769650223381395757727734313623722667277342321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F02LogP1 * (q11EdgeS005G021082F02LogY ^ 2)) = q11EdgeS005G021082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 1 q11EdgeS005G021082F02LogP1 q11EdgeS005G021082F02LogP2 q11EdgeS005G021082F02LogP1_exact hBridge19
theorem q11EdgeS005G021082F02LogP3_exact : (q11EdgeS005G021082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F02LogP3 := by
  have hBridge1 : q11EdgeS005G021082F02LogP3 = N3.frac (3344246744508354767912133376064016055021629103173186323258492668681) (156458806677620476036342778171517021962677731476757421632880017258360687369) := by simp only [q11EdgeS005G021082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F02LogP2 = N3.frac (223631104445381457021634788021362818756433521) (29035769650223381395757727734313623722667277342321) := by simp only [q11EdgeS005G021082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge10 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge9.trans hBridge8
  have hInt11 : (29035769650223381395757727734313623722667277342321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (156458806677620476036342778171517021962677731476757421632880017258360687369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (223631104445381457021634788021362818756433521 : Int) * (14954300533471348455961 : Int) * (156458806677620476036342778171517021962677731476757421632880017258360687369 : Int) = (3344246744508354767912133376064016055021629103173186323258492668681 : Int) * 29035769650223381395757727734313623722667277342321 * 5388484912312864720484889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F02LogP2 * (q11EdgeS005G021082F02LogY ^ 2)) = N3.frac (3344246744508354767912133376064016055021629103173186323258492668681) (156458806677620476036342778171517021962677731476757421632880017258360687369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (156458806677620476036342778171517021962677731476757421632880017258360687369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (156458806677620476036342778171517021962677731476757421632880017258360687369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3344246744508354767912133376064016055021629103173186323258492668681 : Int) * 156458806677620476036342778171517021962677731476757421632880017258360687369 = (3344246744508354767912133376064016055021629103173186323258492668681 : Int) * 156458806677620476036342778171517021962677731476757421632880017258360687369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F02LogP2 * (q11EdgeS005G021082F02LogY ^ 2)) = q11EdgeS005G021082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 2 q11EdgeS005G021082F02LogP2 q11EdgeS005G021082F02LogP3 q11EdgeS005G021082F02LogP2_exact hBridge19
theorem q11EdgeS005G021082F02LogP4_exact : (q11EdgeS005G021082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F02LogP4 := by
  have hBridge1 : q11EdgeS005G021082F02LogP4 = N3.frac (50010870875461110068118121318761001308255773547138251523452289751077323848636027692457441) (843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041) := by simp only [q11EdgeS005G021082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F02LogP3 = N3.frac (3344246744508354767912133376064016055021629103173186323258492668681) (156458806677620476036342778171517021962677731476757421632880017258360687369) := by simp only [q11EdgeS005G021082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge10 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge9.trans hBridge8
  have hInt11 : (156458806677620476036342778171517021962677731476757421632880017258360687369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3344246744508354767912133376064016055021629103173186323258492668681 : Int) * (14954300533471348455961 : Int) * (843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041 : Int) = (50010870875461110068118121318761001308255773547138251523452289751077323848636027692457441 : Int) * 156458806677620476036342778171517021962677731476757421632880017258360687369 * 5388484912312864720484889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F02LogP3 * (q11EdgeS005G021082F02LogY ^ 2)) = N3.frac (50010870875461110068118121318761001308255773547138251523452289751077323848636027692457441) (843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50010870875461110068118121318761001308255773547138251523452289751077323848636027692457441 : Int) * 843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041 = (50010870875461110068118121318761001308255773547138251523452289751077323848636027692457441 : Int) * 843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F02LogP3 * (q11EdgeS005G021082F02LogY ^ 2)) = q11EdgeS005G021082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 3 q11EdgeS005G021082F02LogP3 q11EdgeS005G021082F02LogP4 q11EdgeS005G021082F02LogP3_exact hBridge19
theorem q11EdgeS005G021082F02LogP5_exact : (q11EdgeS005G021082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F02LogP5 := by
  have hBridge1 : q11EdgeS005G021082F02LogP5 = N3.frac (747877593012274801680844026498616852780225086724525515245357921530386554108291641876693623754832305581055255801) (4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449) := by simp only [q11EdgeS005G021082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F02LogP4 = N3.frac (50010870875461110068118121318761001308255773547138251523452289751077323848636027692457441) (843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041) := by simp only [q11EdgeS005G021082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge10 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge9.trans hBridge8
  have hInt11 : (843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50010870875461110068118121318761001308255773547138251523452289751077323848636027692457441 : Int) * (14954300533471348455961 : Int) * (4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449 : Int) = (747877593012274801680844026498616852780225086724525515245357921530386554108291641876693623754832305581055255801 : Int) * 843075919180833224002683638649864229118501581597290581323968115868102548553083219329098977017667041 * 5388484912312864720484889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F02LogP4 * (q11EdgeS005G021082F02LogY ^ 2)) = N3.frac (747877593012274801680844026498616852780225086724525515245357921530386554108291641876693623754832305581055255801) (4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (747877593012274801680844026498616852780225086724525515245357921530386554108291641876693623754832305581055255801 : Int) * 4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449 = (747877593012274801680844026498616852780225086724525515245357921530386554108291641876693623754832305581055255801 : Int) * 4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F02LogP4 * (q11EdgeS005G021082F02LogY ^ 2)) = q11EdgeS005G021082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 4 q11EdgeS005G021082F02LogP4 q11EdgeS005G021082F02LogP5 q11EdgeS005G021082F02LogP4_exact hBridge19
theorem q11EdgeS005G021082F02LogP6_exact : (q11EdgeS005G021082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F02LogP6 := by
  have hBridge1 : q11EdgeS005G021082F02LogP6 = N3.frac (11183986288154729091032480012050625444695495768924635481507398012278879244183806940258503224580651316585087564975457759687825238279761) (24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161) := by simp only [q11EdgeS005G021082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G021082F02LogP5 = N3.frac (747877593012274801680844026498616852780225086724525515245357921530386554108291641876693623754832305581055255801) (4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449) := by simp only [q11EdgeS005G021082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge8 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge10 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge9.trans hBridge8
  have hInt11 : (4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (747877593012274801680844026498616852780225086724525515245357921530386554108291641876693623754832305581055255801 : Int) * (14954300533471348455961 : Int) * (24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161 : Int) = (11183986288154729091032480012050625444695495768924635481507398012278879244183806940258503224580651316585087564975457759687825238279761 : Int) * 4542901870440219938928829289744025386461765049427607017882945760208027511494635394954751763431786716302371699702813073843449 * 5388484912312864720484889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G021082F02LogP5 * (q11EdgeS005G021082F02LogY ^ 2)) = N3.frac (11183986288154729091032480012050625444695495768924635481507398012278879244183806940258503224580651316585087564975457759687825238279761) (24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11183986288154729091032480012050625444695495768924635481507398012278879244183806940258503224580651316585087564975457759687825238279761 : Int) * 24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161 = (11183986288154729091032480012050625444695495768924635481507398012278879244183806940258503224580651316585087564975457759687825238279761 : Int) * 24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G021082F02LogP5 * (q11EdgeS005G021082F02LogY ^ 2)) = q11EdgeS005G021082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02LogY ^ 2) 5 q11EdgeS005G021082F02LogP5 q11EdgeS005G021082F02LogP6 q11EdgeS005G021082F02LogP5_exact hBridge19
def q11EdgeS005G021082F02LogPositive : QI := ⟨((75072596817 : Rat) / 34359738368), ((1201161549073 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082F02LogPositive_exact : logPos q11EdgeS005G021082F02LogArgument q11EdgeS005G021082F02LogK = q11EdgeS005G021082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G021082F02LogArgument q11EdgeS005G021082F02LogK q11EdgeS005G021082F02LogDown q11EdgeS005G021082F02LogUp q11EdgeS005G021082F02LogY q11EdgeS005G021082F02LogH0 q11EdgeS005G021082F02LogP6 q11EdgeS005G021082F02LogPositive
    q11EdgeS005G021082F02LogDown_exact q11EdgeS005G021082F02LogUp_exact q11EdgeS005G021082F02LogY_exact q11EdgeS005G021082F02LogH0_exact q11EdgeS005G021082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F02LogDown = N3.frac (1221799405307) (1099511627776) := by simp only [q11EdgeS005G021082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F02LogUp = N3.frac (305449851327) (274877906944) := by simp only [q11EdgeS005G021082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F02LogY = N3.frac (122287777531) (2321311033083) := by simp only [q11EdgeS005G021082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G021082F02LogH0 = N3.frac (83363709349112946273924787924155990976558550949459878745761517552022191113827072390578569526248336668692226095819608122781948) (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565) := by simp only [q11EdgeS005G021082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F02LogP6 = N3.frac (11183986288154729091032480012050625444695495768924635481507398012278879244183806940258503224580651316585087564975457759687825238279761) (24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161) := by simp only [q11EdgeS005G021082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1221799405307 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G021082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2321311033083 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2321311033083 ≤ (122287777531 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G021082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (122287777531 : Int) * (83363709349112946273924787924155990976558550949459878745761517552022191113827072390578569526248336668692226095819608122781948 : Int) * (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 : Int) = (10194362743043268786137669851895543125482235514503278476671919767582641426102850126504104450602072659599824597514740927226359389846810388 : Int) * 2321311033083 * 83286534291404032213695203645307132085132359239506128661187338937147171044068315574170448996249423132210147827884906353796565 := by decide +kernel
  have hBridge21 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0) = N3.frac (10194362743043268786137669851895543125482235514503278476671919767582641426102850126504104450602072659599824597514740927226359389846810388) (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (10194362743043268786137669851895543125482235514503278476671919767582641426102850126504104450602072659599824597514740927226359389846810388 : Int) * (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 : Int) = (20388725486086537572275339703791086250964471029006556953343839535165282852205700253008208901204145319199649195029481854452718779693620776 : Int) * 1 * 193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) = N3.frac (20388725486086537572275339703791086250964471029006556953343839535165282852205700253008208901204145319199649195029481854452718779693620776) (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (56824204242238985235796295619541848778263099691223825497896505436211225932040162335494119012075879620147474176332758252617276126601041920308427933200964722112363 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (122287777531 : Int) * (11183986288154729091032480012050625444695495768924635481507398012278879244183806940258503224580651316585087564975457759687825238279761 : Int) * (56824204242238985235796295619541848778263099691223825497896505436211225932040162335494119012075879620147474176332758252617276126601041920308427933200964722112363 : Int) = (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091 : Int) * 2321311033083 * 24479358186985017662765116902596630218725014513412537290638580633967211984306664750512416936323306147157161151578739718606352193199055323782156142161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) = N3.frac (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091) (56824204242238985235796295619541848778263099691223825497896505436211225932040162335494119012075879620147474176332758252617276126601041920308427933200964722112363) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2321311033083 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (122287777531 : Int) * (122287777531 : Int) * (5388484912312864720484889 : Int) = (14954300533471348455961 : Int) * 2321311033083 * 2321311033083 := by decide +kernel
  have hBridge36 : (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) = N3.frac (14954300533471348455961) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G021082F02LogY ^ 2) = (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogY) := pow_two q11EdgeS005G021082F02LogY
  have hBridge38 : (q11EdgeS005G021082F02LogY ^ 2) = N3.frac (14954300533471348455961) (5388484912312864720484889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5388484912312864720484889 - (14954300533471348455961 : Int) * 1) * (5388484912312864720484889 : Int) = (5373530611779393372028928 : Int) * 1 * 5388484912312864720484889 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2)) = N3.frac (5373530611779393372028928) (5388484912312864720484889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (56824204242238985235796295619541848778263099691223825497896505436211225932040162335494119012075879620147474176332758252617276126601041920308427933200964722112363 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5388484912312864720484889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (56666503841914572036940522913253908771476497322526830830765496861846694630693135097985210911653296497548679218260940873974823824158339396596337940133459867467776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5373530611779393372028928 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091 : Int) * 5388484912312864720484889 * (56666503841914572036940522913253908771476497322526830830765496861846694630693135097985210911653296497548679218260940873974823824158339396596337940133459867467776 : Int) = (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091 : Int) * 56824204242238985235796295619541848778263099691223825497896505436211225932040162335494119012075879620147474176332758252617276126601041920308427933200964722112363 * (5373530611779393372028928 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))) = N3.frac (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091) (56666503841914572036940522913253908771476497322526830830765496861846694630693135097985210911653296497548679218260940873974823824158339396596337940133459867467776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (56666503841914572036940522913253908771476497322526830830765496861846694630693135097985210911653296497548679218260940873974823824158339396596337940133459867467776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091 : Int) * (28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888 : Int) = (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091 : Int) * 1 * 56666503841914572036940522913253908771476497322526830830765496861846694630693135097985210911653296497548679218260940873974823824158339396596337940133459867467776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2)))) = N3.frac (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091) (28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G021082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G021082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G021082F02LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G021082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((305449851327 : Int) * 1099511627776 - (1221799405307 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G021082F02LogUp - q11EdgeS005G021082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1221799405307 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1221799405307 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1221799405307 : Int) = (1 : Int) * 1099511627776 * (1221799405307 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G021082F02LogUp - q11EdgeS005G021082F02LogDown) / q11EdgeS005G021082F02LogDown) = N3.frac (1) (1221799405307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((20388725486086537572275339703791086250964471029006556953343839535165282852205700253008208901204145319199649195029481854452718779693620776 : Int) * 28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888 - (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091 : Int) * 193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895) * (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) = (164339160801978977399828948848701997765902260920324470900414291963161314970113252129011018685643132749170176455568198023074345170059420957346676774596003668957187 : Int) * 193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 * 28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) = N3.frac (164339160801978977399828948848701997765902260920324470900414291963161314970113252129011018685643132749170176455568198023074345170059420957346676774596003668957187) (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G021082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((164339160801978977399828948848701997765902260920324470900414291963161314970113252129011018685643132749170176455568198023074345170059420957346676774596003668957187 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840) * (148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 : Int) = (324706355938387061914555823233588705327897266675892300158134405066284896419154256275673615137236694524793157990494016661085804571198634839511055452888175318955736432117771213459 : Int) * 1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) + ((q11EdgeS005G021082F02LogK : Rat) * L2.lo)) = N3.frac (324706355938387061914555823233588705327897266675892300158134405066284896419154256275673615137236694524793157990494016661085804571198634839511055452888175318955736432117771213459) (148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((20388725486086537572275339703791086250964471029006556953343839535165282852205700253008208901204145319199649195029481854452718779693620776 : Int) * 28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888 + (1367664827115619971589753762808851083490330730628007606867845752656231191342762808782985649958564818969639438777873285991592432747962478307850091 : Int) * 193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895) * (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) = (164339160801979127842959931566898872638816169893943654836794661043998070433146044314442066389552098877591671897698284683412610736120880032514279050468617532467197 : Int) * 193333950957881799384524624594769966285366532731051051749210697433588770821117125344705263270213708803373535947403660442954214999366759895 * 28333251920957286018470261456626954385738248661263415415382748430923347315346567548992605455826648248774339609130470436987411912079169698298168970066729933733888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) = N3.frac (164339160801979127842959931566898872638816169893943654836794661043998070433146044314442066389552098877591671897698284683412610736120880032514279050468617532467197) (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1221799405307 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((164339160801979127842959931566898872638816169893943654836794661043998070433146044314442066389552098877591671897698284683412610736120880032514279050468617532467197 : Int) * 1221799405307 + (1 : Int) * 1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840) * (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) = (164339160803254565405692327396848567908409074993983854815986127792366859229496428804819595405167139132318795697109008469190754630208320253259443176356887961528317 : Int) * 1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 * 1221799405307 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) + ((q11EdgeS005G021082F02LogUp - q11EdgeS005G021082F02LogDown) / q11EdgeS005G021082F02LogDown)) = N3.frac (164339160803254565405692327396848567908409074993983854815986127792366859229496428804819595405167139132318795697109008469190754630208320253259443176356887961528317) (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G021082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((164339160803254565405692327396848567908409074993983854815986127792366859229496428804819595405167139132318795697109008469190754630208320253259443176356887961528317 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840) * (148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 : Int) = (324706355938508711466952441610807383071385045073834159535920912373176719978240229077541188782500003052618742320266222720271230853666994492794717234891000797775614808130669700461 : Int) * 1558328855652650731015864380114482491215603676369487847846051163700784102344061215194593300070465653682588678502175874034307655164354333406399293353670146355363840 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) + ((q11EdgeS005G021082F02LogUp - q11EdgeS005G021082F02LogDown) / q11EdgeS005G021082F02LogDown)) + ((q11EdgeS005G021082F02LogK : Rat) * L2.hi)) = N3.frac (324706355938508711466952441610807383071385045073834159535920912373176719978240229077541188782500003052618742320266222720271230853666994492794717234891000797775614808130669700461) (148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2402323098144 : Int) * 148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 ≤ (324706355938387061914555823233588705327897266675892300158134405066284896419154256275673615137236694524793157990494016661085804571198634839511055452888175318955736432117771213459 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (324706355938387061914555823233588705327897266675892300158134405066284896419154256275673615137236694524793157990494016661085804571198634839511055452888175318955736432117771213459 : Int) * 1099511627776 < ((2402323098144 : Int)+1) * 148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) + ((q11EdgeS005G021082F02LogK : Rat) * L2.lo))) = N3.frac (2402323098144) 1099511627776 := root129_rdn_cert (2402323098144 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2402323098146 : Int)-1) * 148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 < (324706355938508711466952441610807383071385045073834159535920912373176719978240229077541188782500003052618742320266222720271230853666994492794717234891000797775614808130669700461 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (324706355938508711466952441610807383071385045073834159535920912373176719978240229077541188782500003052618742320266222720271230853666994492794717234891000797775614808130669700461 : Int) * 1099511627776 ≤ (2402323098146 : Int) * 148613820615067551709734380732963799592552535664509568008999935503080759272009011764010744101568761223086231088845813182287946239886697140350274405829443584000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) + ((q11EdgeS005G021082F02LogUp - q11EdgeS005G021082F02LogDown) / q11EdgeS005G021082F02LogDown)) + ((q11EdgeS005G021082F02LogK : Rat) * L2.hi))) = N3.frac (2402323098146) 1099511627776 := root129_rup_cert (2402323098146 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G021082F02LogPositive.lo = N3.frac (75072596817) (34359738368) := by simp only [q11EdgeS005G021082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G021082F02LogPositive.hi = N3.frac (1201161549073) (549755813888) := by simp only [q11EdgeS005G021082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2402323098144 : Int) * 34359738368 = (75072596817 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) + ((q11EdgeS005G021082F02LogK : Rat) * L2.lo))) = q11EdgeS005G021082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2402323098146 : Int) * 549755813888 = (1201161549073 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G021082F02LogY * q11EdgeS005G021082F02LogP6) / ((1 : Rat) - (q11EdgeS005G021082F02LogY ^ 2))))) + ((q11EdgeS005G021082F02LogUp - q11EdgeS005G021082F02LogDown) / q11EdgeS005G021082F02LogDown)) + ((q11EdgeS005G021082F02LogK : Rat) * L2.hi))) = q11EdgeS005G021082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G021082F02LogValue : QI := ⟨((75072596817 : Rat) / 34359738368), ((1201161549073 : Rat) / 549755813888)⟩
theorem q11EdgeS005G021082F02LogValue_exact : logI q11EdgeS005G021082F02LogArgument = q11EdgeS005G021082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G021082F02LogArgument q11EdgeS005G021082F02LogK q11EdgeS005G021082F02LogPositive q11EdgeS005G021082F02LogValue q11EdgeS005G021082F02LogK_exact q11EdgeS005G021082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F02LogArgument = N3.frac (6004699159818145335956101442106949558722458921) (675462408030653980970098047889188498025000000) := by simp only [q11EdgeS005G021082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (675462408030653980970098047889188498025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 675462408030653980970098047889188498025000000 < (6004699159818145335956101442106949558722458921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G021082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F02LogPositive.lo = N3.frac (75072596817) (34359738368) := by simp only [q11EdgeS005G021082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G021082F02LogPositive.hi = N3.frac (1201161549073) (549755813888) := by simp only [q11EdgeS005G021082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G021082F02LogValue.lo = N3.frac (75072596817) (34359738368) := by simp only [q11EdgeS005G021082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G021082F02LogValue.hi = N3.frac (1201161549073) (549755813888) := by simp only [q11EdgeS005G021082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (75072596817 : Int) * 34359738368 = (75072596817 : Int) * 34359738368 := by decide +kernel
  have hBridge16 : q11EdgeS005G021082F02LogPositive.lo = q11EdgeS005G021082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1201161549073 : Int) * 549755813888 = (1201161549073 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G021082F02LogPositive.hi = q11EdgeS005G021082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G021082F02AtanMagnitude : Rat := ((73853502214278818851661 : Rat) / 23459739352850000000000)
def q11EdgeS005G021082F02AtanReduced : Rat := ((23459739352850000000000 : Rat) / 73853502214278818851661)
def q11EdgeS005G021082F02AtanRatio : Rat := ((19985455197121181148339 : Rat) / 318873748209965275406644)
def q11EdgeS005G021082F02AtanDown : Rat := ((17228009909 : Rat) / 274877906944)
def q11EdgeS005G021082F02AtanUp : Rat := ((68912039637 : Rat) / 1099511627776)
def q11EdgeS005G021082F02AtanIndex : Nat := 1
theorem q11EdgeS005G021082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G021082F02AtanArgument = q11EdgeS005G021082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G021082F02AtanArgument = N3.frac (73853502214278818851661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 23459739352850000000000 ≤ (73853502214278818851661 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G021082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G021082F02AtanMagnitude = N3.frac (73853502214278818851661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (73853502214278818851661 : Int) * 23459739352850000000000 = (73853502214278818851661 : Int) * 23459739352850000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G021082F02AtanArgument = q11EdgeS005G021082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G021082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G021082F02AtanMagnitude = q11EdgeS005G021082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G021082F02AtanMagnitude = N3.frac (73853502214278818851661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 23459739352850000000000 < (73853502214278818851661 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (23459739352850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 23459739352850000000000 * (73853502214278818851661 : Int) = (23459739352850000000000 : Int) * 1 * (73853502214278818851661 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G021082F02AtanMagnitude) = N3.frac (23459739352850000000000) (73853502214278818851661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G021082F02AtanReduced = N3.frac (23459739352850000000000) (73853502214278818851661) := by simp only [q11EdgeS005G021082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (23459739352850000000000 : Int) * 73853502214278818851661 = (23459739352850000000000 : Int) * 73853502214278818851661 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G021082F02AtanMagnitude) = q11EdgeS005G021082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G021082F02AtanIndex_exact : atIdx q11EdgeS005G021082F02AtanReduced = q11EdgeS005G021082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G021082F02AtanReduced = N3.frac (23459739352850000000000) (73853502214278818851661) := by simp only [q11EdgeS005G021082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (73853502214278818851661 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 73853502214278818851661 ≤ (23459739352850000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G021082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (73853502214278818851661 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (23459739352850000000000 : Int) * 8 < (3 : Int) * 73853502214278818851661 := by decide +kernel
  have hBridge25 : q11EdgeS005G021082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G021082F02AtanIndex]
theorem q11EdgeS005G021082F02AtanRatio_exact : (q11EdgeS005G021082F02AtanReduced - (q11EdgeS005G021082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G021082F02AtanReduced * ((q11EdgeS005G021082F02AtanIndex : Rat) / 4)) = q11EdgeS005G021082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G021082F02AtanReduced = N3.frac (23459739352850000000000) (73853502214278818851661) := by simp only [q11EdgeS005G021082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G021082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G021082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G021082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G021082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (295414008857115275406644 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((23459739352850000000000 : Int) * 4 - (1 : Int) * 73853502214278818851661) * (295414008857115275406644 : Int) = (19985455197121181148339 : Int) * 73853502214278818851661 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G021082F02AtanReduced - ((q11EdgeS005G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (19985455197121181148339) (295414008857115275406644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23459739352850000000000 : Int) * (1 : Int) * (73853502214278818851661 : Int) = (5864934838212500000000 : Int) * 73853502214278818851661 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G021082F02AtanReduced * ((q11EdgeS005G021082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5864934838212500000000) (73853502214278818851661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 73853502214278818851661 + (5864934838212500000000 : Int) * 1) * (73853502214278818851661 : Int) = (79718437052491318851661 : Int) * 1 * 73853502214278818851661 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G021082F02AtanReduced * ((q11EdgeS005G021082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (79718437052491318851661) (73853502214278818851661) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (295414008857115275406644 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (73853502214278818851661 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (318873748209965275406644 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (79718437052491318851661 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (19985455197121181148339 : Int) * 73853502214278818851661 * (318873748209965275406644 : Int) = (19985455197121181148339 : Int) * 295414008857115275406644 * (79718437052491318851661 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G021082F02AtanReduced - ((q11EdgeS005G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F02AtanReduced * ((q11EdgeS005G021082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19985455197121181148339) (318873748209965275406644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G021082F02AtanRatio = N3.frac (19985455197121181148339) (318873748209965275406644) := by simp only [q11EdgeS005G021082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (318873748209965275406644 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (318873748209965275406644 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (19985455197121181148339 : Int) * 318873748209965275406644 = (19985455197121181148339 : Int) * 318873748209965275406644 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G021082F02AtanReduced - ((q11EdgeS005G021082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G021082F02AtanReduced * ((q11EdgeS005G021082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G021082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G021082F02AtanDown_exact : rdn q11EdgeS005G021082F02AtanRatio = q11EdgeS005G021082F02AtanDown := by
  have hBridge1 : q11EdgeS005G021082F02AtanRatio = N3.frac (19985455197121181148339) (318873748209965275406644) := by simp only [q11EdgeS005G021082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (318873748209965275406644 : Nat) := by decide +kernel
  have hInt3 : (68912039636 : Int) * 318873748209965275406644 ≤ (19985455197121181148339 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (19985455197121181148339 : Int) * 1099511627776 < ((68912039636 : Int)+1) * 318873748209965275406644 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G021082F02AtanRatio) = N3.frac (68912039636) 1099511627776 := root129_rdn_cert (68912039636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68912039636 : Int) * 274877906944 = (17228009909 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G021082F02AtanRatio) = q11EdgeS005G021082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G021082F02AtanUp_exact : rup q11EdgeS005G021082F02AtanRatio = q11EdgeS005G021082F02AtanUp := by
  have hBridge1 : q11EdgeS005G021082F02AtanRatio = N3.frac (19985455197121181148339) (318873748209965275406644) := by simp only [q11EdgeS005G021082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (318873748209965275406644 : Nat) := by decide +kernel
  have hInt3 : ((68912039637 : Int)-1) * 318873748209965275406644 < (19985455197121181148339 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (19985455197121181148339 : Int) * 1099511627776 ≤ (68912039637 : Int) * 318873748209965275406644 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G021082F02AtanRatio) = N3.frac (68912039637) 1099511627776 := root129_rup_cert (68912039637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G021082F02AtanUp = N3.frac (68912039637) (1099511627776) := by simp only [q11EdgeS005G021082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68912039637 : Int) * 1099511627776 = (68912039637 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G021082F02AtanRatio) = q11EdgeS005G021082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G021082F02AtanH0 : Rat := ((774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143 : Rat) / (315 * 2 ^ 380))
def q11EdgeS005G021082F02AtanH1 : Rat := ((3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937 : Rat) / (315 * 2 ^ 304))
def q11EdgeS005G021082F02AtanH2 : Rat := ((27099608063447893237509375734452184749219316388694611966612563972696903 : Rat) / (315 * 2 ^ 228))
def q11EdgeS005G021082F02AtanH3 : Rat := ((51224440163533080982191896871273455189630580365 : Rat) / (63 * 2 ^ 152))
def q11EdgeS005G021082F02AtanH4 : Rat := ((75315023823294194355997 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G021082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G021082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G021082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G021082F02AtanP1 : Rat := ((296804325424602188281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G021082F02AtanP2 : Rat := ((88092807590753156952817248943013773734961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G021082F02AtanP3 : Rat := ((26146326331732765865850858363963420348193811101313243114192041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G021082F02AtanP4 : Rat := ((7760342749221457029159768484535663452457988905183318895587420268508220775873671521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G021082F02AtanP5 : Rat := ((2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G021082F02AtanP6 : Rat := ((683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G021082F02AtanH6_exact : hsum (-q11EdgeS005G021082F02AtanDown ^ 2) 6 0 = q11EdgeS005G021082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge8 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (-296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G021082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G021082F02AtanH5_exact : hsum (-q11EdgeS005G021082F02AtanDown ^ 2) 5 1 = q11EdgeS005G021082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge8 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (-296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G021082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-296804325424602188281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH6)) = q11EdgeS005G021082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F02AtanDown ^ 2) 5 0 q11EdgeS005G021082F02AtanH6 q11EdgeS005G021082F02AtanH5 q11EdgeS005G021082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad759d035de5ef6e : q11EdgeS005G021082F02AtanH4 = N3.frac (75315023823294194355997) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanH4_exact : hsum (-q11EdgeS005G021082F02AtanDown ^ 2) 4 2 = q11EdgeS005G021082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge8 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (-296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F02AtanH4 = N3.frac (75315023823294194355997) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ad759d035de5ef6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G021082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-296804325424602188281 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-26982211402236562571 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH5) = N3.frac (-26982211402236562571) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-26982211402236562571 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75315023823294194355997 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH5)) = N3.frac (75315023823294194355997) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75315023823294194355997 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75315023823294194355997 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH5)) = q11EdgeS005G021082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F02AtanDown ^ 2) 4 1 q11EdgeS005G021082F02AtanH5 q11EdgeS005G021082F02AtanH4 q11EdgeS005G021082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0a7f91422af3d7ce : q11EdgeS005G021082F02AtanH3 = N3.frac (51224440163533080982191896871273455189630580365) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanH3_exact : hsum (-q11EdgeS005G021082F02AtanDown ^ 2) 3 3 = q11EdgeS005G021082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge8 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (-296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F02AtanH3 = N3.frac (51224440163533080982191896871273455189630580365) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0a7f91422af3d7ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F02AtanH4 = N3.frac (75315023823294194355997) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ad759d035de5ef6e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-296804325424602188281 : Int) * (75315023823294194355997 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-22353824840210676558056861272624245735471157 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH4) = N3.frac (-22353824840210676558056861272624245735471157) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-22353824840210676558056861272624245735471157 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51224440163533080982191896871273455189630580365 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH4)) = N3.frac (51224440163533080982191896871273455189630580365) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51224440163533080982191896871273455189630580365 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51224440163533080982191896871273455189630580365 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH4)) = q11EdgeS005G021082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F02AtanDown ^ 2) 3 2 q11EdgeS005G021082F02AtanH4 q11EdgeS005G021082F02AtanH3 q11EdgeS005G021082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_05550bb03917f451 : q11EdgeS005G021082F02AtanH2 = N3.frac (27099608063447893237509375734452184749219316388694611966612563972696903) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanH2_exact : hsum (-q11EdgeS005G021082F02AtanDown ^ 2) 2 4 = q11EdgeS005G021082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge8 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (-296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F02AtanH2 = N3.frac (27099608063447893237509375734452184749219316388694611966612563972696903) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_05550bb03917f451
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F02AtanH3 = N3.frac (51224440163533080982191896871273455189630580365) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0a7f91422af3d7ce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-296804325424602188281 : Int) * (51224440163533080982191896871273455189630580365 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-15203635407990335102995094652720593961385037845257018867975031702565 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH3) = N3.frac (-15203635407990335102995094652720593961385037845257018867975031702565) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-15203635407990335102995094652720593961385037845257018867975031702565 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27099608063447893237509375734452184749219316388694611966612563972696903 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH3)) = N3.frac (27099608063447893237509375734452184749219316388694611966612563972696903) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27099608063447893237509375734452184749219316388694611966612563972696903 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27099608063447893237509375734452184749219316388694611966612563972696903 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH3)) = q11EdgeS005G021082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F02AtanDown ^ 2) 2 3 q11EdgeS005G021082F02AtanH3 q11EdgeS005G021082F02AtanH2 q11EdgeS005G021082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24ca196938342f0d : q11EdgeS005G021082F02AtanH1 = N3.frac (3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanH1_exact : hsum (-q11EdgeS005G021082F02AtanDown ^ 2) 1 5 = q11EdgeS005G021082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge8 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (-296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F02AtanH1 = N3.frac (3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_24ca196938342f0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F02AtanH2 = N3.frac (27099608063447893237509375734452184749219316388694611966612563972696903) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_05550bb03917f451
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-296804325424602188281 : Int) * (27099608063447893237509375734452184749219316388694611966612563972696903 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-8043280890542762010328443104501202546369972684987758880921983196493486298220682750951593743 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH2) = N3.frac (-8043280890542762010328443104501202546369972684987758880921983196493486298220682750951593743) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-8043280890542762010328443104501202546369972684987758880921983196493486298220682750951593743 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH2)) = N3.frac (3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH2)) = q11EdgeS005G021082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F02AtanDown ^ 2) 1 4 q11EdgeS005G021082F02AtanH2 q11EdgeS005G021082F02AtanH1 q11EdgeS005G021082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f7f1d5bd9389515 : q11EdgeS005G021082F02AtanH0 = N3.frac (774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanH0_exact : hsum (-q11EdgeS005G021082F02AtanDown ^ 2) 0 6 = q11EdgeS005G021082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge8 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (-296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G021082F02AtanH0 = N3.frac (774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f7f1d5bd9389515
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G021082F02AtanH1 = N3.frac (3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_24ca196938342f0d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-296804325424602188281 : Int) * (3414177159351393862920660313423254108020096928673785142187793971718867097304184983637155997937 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-1013342548661374986332919389703503489799366967766851852562693559587249490819889140193129630838949292748414521576297 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH1) = N3.frac (-1013342548661374986332919389703503489799366967766851852562693559587249490819889140193129630838949292748414521576297) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-1013342548661374986332919389703503489799366967766851852562693559587249490819889140193129630838949292748414521576297 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH1)) = N3.frac (774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G021082F02AtanDown ^ 2)) * q11EdgeS005G021082F02AtanH1)) = q11EdgeS005G021082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G021082F02AtanDown ^ 2) 0 5 q11EdgeS005G021082F02AtanH1 q11EdgeS005G021082F02AtanH0 q11EdgeS005G021082F02AtanH1_exact hBridge33
theorem q11EdgeS005G021082F02AtanP0_exact : (q11EdgeS005G021082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G021082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G021082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G021082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cee2c6f52a02cd3b : q11EdgeS005G021082F02AtanP1 = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanP1_exact : (q11EdgeS005G021082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G021082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G021082F02AtanP1 = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cee2c6f52a02cd3b
  have hBridge2 : q11EdgeS005G021082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G021082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge10 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (296804325424602188281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F02AtanP0 * (q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296804325424602188281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (296804325424602188281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F02AtanP0 * (q11EdgeS005G021082F02AtanDown ^ 2)) = q11EdgeS005G021082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02AtanDown ^ 2) 0 q11EdgeS005G021082F02AtanP0 q11EdgeS005G021082F02AtanP1 q11EdgeS005G021082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da0ae408b7837e52 : q11EdgeS005G021082F02AtanP2 = N3.frac (88092807590753156952817248943013773734961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanP2_exact : (q11EdgeS005G021082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G021082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G021082F02AtanP2 = N3.frac (88092807590753156952817248943013773734961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_da0ae408b7837e52
  have hBridge2 : q11EdgeS005G021082F02AtanP1 = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cee2c6f52a02cd3b
  have hBridge3 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge10 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296804325424602188281 : Int) * (296804325424602188281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (88092807590753156952817248943013773734961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F02AtanP1 * (q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (88092807590753156952817248943013773734961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88092807590753156952817248943013773734961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (88092807590753156952817248943013773734961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F02AtanP1 * (q11EdgeS005G021082F02AtanDown ^ 2)) = q11EdgeS005G021082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02AtanDown ^ 2) 1 q11EdgeS005G021082F02AtanP1 q11EdgeS005G021082F02AtanP2 q11EdgeS005G021082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ba544d427f53c8d : q11EdgeS005G021082F02AtanP3 = N3.frac (26146326331732765865850858363963420348193811101313243114192041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanP3_exact : (q11EdgeS005G021082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G021082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G021082F02AtanP3 = N3.frac (26146326331732765865850858363963420348193811101313243114192041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2ba544d427f53c8d
  have hBridge2 : q11EdgeS005G021082F02AtanP2 = N3.frac (88092807590753156952817248943013773734961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_da0ae408b7837e52
  have hBridge3 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge10 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88092807590753156952817248943013773734961 : Int) * (296804325424602188281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (26146326331732765865850858363963420348193811101313243114192041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F02AtanP2 * (q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (26146326331732765865850858363963420348193811101313243114192041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26146326331732765865850858363963420348193811101313243114192041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (26146326331732765865850858363963420348193811101313243114192041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F02AtanP2 * (q11EdgeS005G021082F02AtanDown ^ 2)) = q11EdgeS005G021082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02AtanDown ^ 2) 2 q11EdgeS005G021082F02AtanP2 q11EdgeS005G021082F02AtanP3 q11EdgeS005G021082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a49b3ba8f6ba2c07 : q11EdgeS005G021082F02AtanP4 = N3.frac (7760342749221457029159768484535663452457988905183318895587420268508220775873671521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanP4_exact : (q11EdgeS005G021082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G021082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G021082F02AtanP4 = N3.frac (7760342749221457029159768484535663452457988905183318895587420268508220775873671521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a49b3ba8f6ba2c07
  have hBridge2 : q11EdgeS005G021082F02AtanP3 = N3.frac (26146326331732765865850858363963420348193811101313243114192041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_2ba544d427f53c8d
  have hBridge3 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge10 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26146326331732765865850858363963420348193811101313243114192041 : Int) * (296804325424602188281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7760342749221457029159768484535663452457988905183318895587420268508220775873671521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F02AtanP3 * (q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (7760342749221457029159768484535663452457988905183318895587420268508220775873671521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7760342749221457029159768484535663452457988905183318895587420268508220775873671521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7760342749221457029159768484535663452457988905183318895587420268508220775873671521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F02AtanP3 * (q11EdgeS005G021082F02AtanDown ^ 2)) = q11EdgeS005G021082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02AtanDown ^ 2) 3 q11EdgeS005G021082F02AtanP3 q11EdgeS005G021082F02AtanP4 q11EdgeS005G021082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af5463f141c3224c : q11EdgeS005G021082F02AtanP5 = N3.frac (2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanP5_exact : (q11EdgeS005G021082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G021082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G021082F02AtanP5 = N3.frac (2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_af5463f141c3224c
  have hBridge2 : q11EdgeS005G021082F02AtanP4 = N3.frac (7760342749221457029159768484535663452457988905183318895587420268508220775873671521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a49b3ba8f6ba2c07
  have hBridge3 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge10 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7760342749221457029159768484535663452457988905183318895587420268508220775873671521 : Int) * (296804325424602188281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F02AtanP4 * (q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F02AtanP4 * (q11EdgeS005G021082F02AtanDown ^ 2)) = q11EdgeS005G021082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02AtanDown ^ 2) 4 q11EdgeS005G021082F02AtanP4 q11EdgeS005G021082F02AtanP5 q11EdgeS005G021082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_65d9db64ccd01975 : q11EdgeS005G021082F02AtanP6 = N3.frac (683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanP6_exact : (q11EdgeS005G021082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G021082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G021082F02AtanP6 = N3.frac (683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_65d9db64ccd01975
  have hBridge2 : q11EdgeS005G021082F02AtanP5 = N3.frac (2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_af5463f141c3224c
  have hBridge3 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17228009909 : Int) * (17228009909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (296804325424602188281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G021082F02AtanDown ^ 2) = (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanDown) := pow_two q11EdgeS005G021082F02AtanDown
  have hBridge10 : (q11EdgeS005G021082F02AtanDown ^ 2) = N3.frac (296804325424602188281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2303303294746377342186292665869327454735144797960241463425826377810576025278364493935956902430389645401 : Int) * (296804325424602188281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G021082F02AtanP5 * (q11EdgeS005G021082F02AtanDown ^ 2)) = N3.frac (683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G021082F02AtanP5 * (q11EdgeS005G021082F02AtanDown ^ 2)) = q11EdgeS005G021082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G021082F02AtanDown ^ 2) 5 q11EdgeS005G021082F02AtanP5 q11EdgeS005G021082F02AtanP6 q11EdgeS005G021082F02AtanP5_exact hBridge19
def q11EdgeS005G021082F02AtanSeries : QI := ⟨((13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881 : Rat) / (4095 * 2 ^ 494)), ((13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS005G021082F02AtanShifted : QI := ⟨((6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881 : Rat) / (390529632568359375 * 2 ^ 494)), ((6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS005G021082F02AtanPositive : QI := ⟨((25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313 : Rat) / (390529632568359375 * 2 ^ 494)), ((25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS005G021082F02AtanValue : QI := ⟨((1388929918595 : Rat) / 1099511627776), ((1388929918597 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d2cb14645a8b9a12 : q11EdgeS005G021082F02AtanSeries.lo = N3.frac (13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2d64257712accd0 : q11EdgeS005G021082F02AtanSeries.hi = N3.frac (13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanSeries_exact : atser q11EdgeS005G021082F02AtanRatio = q11EdgeS005G021082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G021082F02AtanRatio q11EdgeS005G021082F02AtanDown q11EdgeS005G021082F02AtanUp q11EdgeS005G021082F02AtanH0 q11EdgeS005G021082F02AtanP6 q11EdgeS005G021082F02AtanSeries
    q11EdgeS005G021082F02AtanDown_exact q11EdgeS005G021082F02AtanUp_exact q11EdgeS005G021082F02AtanH0_exact q11EdgeS005G021082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F02AtanDown = N3.frac (17228009909) (274877906944) := by simp only [q11EdgeS005G021082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G021082F02AtanUp = N3.frac (68912039637) (1099511627776) := by simp only [q11EdgeS005G021082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G021082F02AtanH0 = N3.frac (774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f7f1d5bd9389515
  have hBridge7 : q11EdgeS005G021082F02AtanP6 = N3.frac (683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_65d9db64ccd01975
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (17228009909 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G021082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (17228009909 : Int) * (774713654442854934505410682581873893297707999919521629422669332836500397885531444772025237262207827385632074037589143 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (13346774515379106685908761253634977137521322109602089834233573215337647931654378378263537033551392481417030935747807394074817987 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanH0) = N3.frac (13346774515379106685908761253634977137521322109602089834233573215337647931654378378263537033551392481417030935747807394074817987) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17228009909 : Int) * (683630380645462192467045569335452876097450304014145300880426736239018701993070352764937017944883113631883010037748227745681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (11777590971853464467707126224465728694409423087190757719733778236074343590372934086768460492915357097496853475259072931649780999953029 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanP6) = N3.frac (11777590971853464467707126224465728694409423087190757719733778236074343590372934086768460492915357097496853475259072931649780999953029) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11777590971853464467707126224465728694409423087190757719733778236074343590372934086768460492915357097496853475259072931649780999953029 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (11777590971853464467707126224465728694409423087190757719733778236074343590372934086768460492915357097496853475259072931649780999953029 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanP6) / (13 : Rat)) = N3.frac (11777590971853464467707126224465728694409423087190757719733778236074343590372934086768460492915357097496853475259072931649780999953029) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((13346774515379106685908761253634977137521322109602089834233573215337647931654378378263537033551392481417030935747807394074817987 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (11777590971853464467707126224465728694409423087190757719733778236074343590372934086768460492915357097496853475259072931649780999953029 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanH0) - ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanP6) / (13 : Rat))) = N3.frac (13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((13346774515379106685908761253634977137521322109602089834233573215337647931654378378263537033551392481417030935747807394074817987 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (11777590971853464467707126224465728694409423087190757719733778236074343590372934086768460492915357097496853475259072931649780999953029 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (13109899010175773176482255926579686663468911079876589477676848086882415871421521019272195386492508231697641989713912858023694285727349856636534251594151 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanH0) + ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanP6) / (13 : Rat))) = N3.frac (13109899010175773176482255926579686663468911079876589477676848086882415871421521019272195386492508231697641989713912858023694285727349856636534251594151) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((68912039637 : Int) * 274877906944 - (17228009909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G021082F02AtanUp - q11EdgeS005G021082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((13109899010175773176482255926579686663468911079876589477676848086882415871421521019272195386492508231697641989713912858023694285727349856636534251594151 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanH0) + ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F02AtanUp - q11EdgeS005G021082F02AtanDown)) = N3.frac (13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G021082F02AtanSeries.lo = N3.frac (13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2cb14645a8b9a12
  have hBridge52 : q11EdgeS005G021082F02AtanSeries.hi = N3.frac (13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2d64257712accd0
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanH0) - ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanP6) / (13 : Rat))) = q11EdgeS005G021082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanH0) + ((q11EdgeS005G021082F02AtanDown * q11EdgeS005G021082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G021082F02AtanUp - q11EdgeS005G021082F02AtanDown)) = q11EdgeS005G021082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eceeb2ed56142a5d : q11EdgeS005G021082F02AtanShifted.lo = N3.frac (6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14f361458504e1a4 : q11EdgeS005G021082F02AtanShifted.hi = N3.frac (6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanShifted_exact : atanS q11EdgeS005G021082F02AtanReduced = q11EdgeS005G021082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G021082F02AtanReduced q11EdgeS005G021082F02AtanRatio q11EdgeS005G021082F02AtanIndex q11EdgeS005G021082F02AtanSeries q11EdgeS005G021082F02AtanShifted
    q11EdgeS005G021082F02AtanIndex_exact q11EdgeS005G021082F02AtanRatio_exact q11EdgeS005G021082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G021082F02AtanSeries.lo = N3.frac (13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2cb14645a8b9a12
  have hBridge9 : q11EdgeS005G021082F02AtanSeries.hi = N3.frac (13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d2d64257712accd0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (13109899010175765756599943658897072007979389666467511999740303156705052439141232292435733451544033567567531453038941435006004872511402917274504281185881 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G021082F02AtanSeries.lo) = N3.frac (6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (13109899010366263069345648580454853447040199308239991805485780404120988822822782963900954714237836382268705144976077499686264525640170605031361580638631 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G021082F02AtanSeries.hi) = N3.frac (6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G021082F02AtanShifted.lo = N3.frac (6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eceeb2ed56142a5d
  have hBridge21 : q11EdgeS005G021082F02AtanShifted.hi = N3.frac (6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14f361458504e1a4
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G021082F02AtanSeries.lo) = q11EdgeS005G021082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G021082F02AtanSeries.hi) = q11EdgeS005G021082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G021082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_18603d43722e1764 : q11EdgeS005G021082F02AtanPositive.lo = N3.frac (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_419b85b508340d6a : q11EdgeS005G021082F02AtanPositive.hi = N3.frac (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G021082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G021082F02AtanPositive_exact : atanP q11EdgeS005G021082F02AtanMagnitude = q11EdgeS005G021082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G021082F02AtanMagnitude q11EdgeS005G021082F02AtanReduced q11EdgeS005G021082F02AtanShifted q11EdgeS005G021082F02AtanPositive
    q11EdgeS005G021082F02AtanReduced_exact q11EdgeS005G021082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F02AtanMagnitude = N3.frac (73853502214278818851661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 23459739352850000000000 < (73853502214278818851661 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G021082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G021082F02AtanShifted.lo = N3.frac (6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eceeb2ed56142a5d
  have hBridge24 : q11EdgeS005G021082F02AtanShifted.hi = N3.frac (6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14f361458504e1a4
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (6143537890832918469593130709857060328506514548862443414986600962385441640101992924992097141156087176327975558535230709799590184179537308280282354333595517379344468727 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082F02AtanShifted.hi) = N3.frac (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (6143537890814751230102183308246496016144886969098231127583904290017820234408868095344434655608786502686161120519820609597920282952710031040118735268181444256147567881 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082F02AtanShifted.lo) = N3.frac (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G021082F02AtanPositive.lo = N3.frac (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18603d43722e1764
  have hBridge46 : q11EdgeS005G021082F02AtanPositive.hi = N3.frac (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_419b85b508340d6a
  have hInt47 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G021082F02AtanShifted.hi) = q11EdgeS005G021082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G021082F02AtanShifted.lo) = q11EdgeS005G021082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G021082F02AtanValue_exact : atanI q11EdgeS005G021082F02AtanArgument = q11EdgeS005G021082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G021082F02AtanArgument q11EdgeS005G021082F02AtanMagnitude q11EdgeS005G021082F02AtanPositive q11EdgeS005G021082F02AtanValue
    q11EdgeS005G021082F02AtanMagnitude_exact q11EdgeS005G021082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F02AtanArgument = N3.frac (73853502214278818851661) (23459739352850000000000) := by simp only [q11EdgeS005G021082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (23459739352850000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 23459739352850000000000 ≤ (73853502214278818851661 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G021082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G021082F02AtanPositive.lo = N3.frac (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18603d43722e1764
  have hBridge10 : q11EdgeS005G021082F02AtanPositive.hi = N3.frac (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_419b85b508340d6a
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1388929918595 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12641043084274204171345801862612870256537936084267892887241771351706818432987780414342748052538530665290230272265073682231867238625598733258990116810695045743418277888 rfl
  have hInt13 : (25232039583973196466787050586265824498979210482702993248814124008194541727309530661802103056654236700744733733635246602475674858520650547417349172714503177009474434313 : Int) * 1099511627776 < ((1388929918595 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7333269905638277371634886662391842277900359844190008460833615757146146052116813670645773028781781243927724857332051506450725668259847404755475931189304954256581722111 rfl
  have hBridge14 : (rdn q11EdgeS005G021082F02AtanPositive.lo) = N3.frac (1388929918595) 1099511627776 := root129_rdn_cert (1388929918595 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1388929918597 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12641821269059676735824154705786681444649850332425355056720057657358777149828517773219214630038299978521428460378648383430594086562734578662981839816503265247178522623 rfl
  have hInt17 : (25232039583991363706377869552825951219055741505092229098889012160204452639743032426994030364627060344811490777057258262223434535395463450600925756314344480822743665399 : Int) * 1099511627776 ≤ (1388929918597 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7332491720852804807156533819218031089788445596032546291355329451494187335276076311769306451282011930696526669218476805251998820322711559351484208183496734752821477376 rfl
  have hBridge18 : (rup q11EdgeS005G021082F02AtanPositive.hi) = N3.frac (1388929918597) 1099511627776 := root129_rup_cert (1388929918597 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G021082F02AtanValue.lo = N3.frac (1388929918595) (1099511627776) := by simp only [q11EdgeS005G021082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G021082F02AtanValue.hi = N3.frac (1388929918597) (1099511627776) := by simp only [q11EdgeS005G021082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1388929918595 : Int) * 1099511627776 = (1388929918595 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G021082F02AtanPositive.lo) = q11EdgeS005G021082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1388929918597 : Int) * 1099511627776 = (1388929918597 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G021082F02AtanPositive.hi) = q11EdgeS005G021082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G021082F02 : EV := ⟨⟨((1542580284527 : Rat) / 1099511627776), ((1542580284533 : Rat) / 1099511627776)⟩, ⟨((75072596817 : Rat) / 68719476736), ((1201161549073 : Rat) / 1099511627776)⟩, ⟨((1388929918595 : Rat) / 1099511627776), ((1388929918597 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G021082F02AtU_exact : edge q11EdgeS005G021082F02U q11EdgeS005G021082Y = q11EdgeS005G021082F02 := by
  refine q11Edge082_exact q11EdgeS005G021082F02U q11EdgeS005G021082Y q11EdgeS005G021082F02LogArgument q11EdgeS005G021082F02AtanArgument q11EdgeS005G021082F02LogValue q11EdgeS005G021082F02AtanValue q11EdgeS005G021082F02
    q11EdgeS005G021082F02LogArgument_exact q11EdgeS005G021082F02AtanArgument_exact q11EdgeS005G021082F02LogValue_exact q11EdgeS005G021082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G021082F02U = N3.frac (73853502214278818851661) (25989659636683470445000) := by simp only [q11EdgeS005G021082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (25989659636683470445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 25989659636683470445000 ≤ (73853502214278818851661 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G021082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (5197931927336694089 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 5197931927336694089 ≤ (4691947870570000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G021082F02LogValue.lo = N3.frac (75072596817) (34359738368) := by simp only [q11EdgeS005G021082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G021082F02LogValue.hi = N3.frac (1201161549073) (549755813888) := by simp only [q11EdgeS005G021082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (75072596817 : Int) * (68719476736 : Int) = (75072596817 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.lo) = N3.frac (75072596817) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1201161549073 : Int) * (1099511627776 : Int) = (1201161549073 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.hi) = N3.frac (1201161549073) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G021082F02AtanValue.lo = N3.frac (1388929918595) (1099511627776) := by simp only [q11EdgeS005G021082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G021082F02AtanValue.hi = N3.frac (1388929918597) (1099511627776) := by simp only [q11EdgeS005G021082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((75072596817 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (6353120081 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.lo) - (1 : Rat)) = N3.frac (6353120081) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1785995810779627959440921067520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (73853502214278818851661 : Int) * (6353120081 : Int) * (1785995810779627959440921067520000 : Int) = (469200167969712728979448859304541 : Int) * 25989659636683470445000 * 68719476736 := by decide +kernel
  have hBridge47 : (q11EdgeS005G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.lo) - (1 : Rat))) = N3.frac (469200167969712728979448859304541) (1785995810779627959440921067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4691947870570000000 : Int) * (1388929918595 : Int) * (44649895269490698986023026688 : Int) = (50912396671271669501946484375 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G021082Y * q11EdgeS005G021082F02AtanValue.lo) = N3.frac (50912396671271669501946484375) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1785995810779627959440921067520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1785995810779627959440921067520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((469200167969712728979448859304541 : Int) * 44649895269490698986023026688 + (50912396671271669501946484375 : Int) * 1785995810779627959440921067520000) * (1785995810779627959440921067520000 : Int) = (2505696034820579509057308234304541 : Int) * 1785995810779627959440921067520000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F02AtanValue.lo)) = N3.frac (2505696034820579509057308234304541) (1785995810779627959440921067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1201161549073 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (101649921297 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.hi) - (1 : Rat)) = N3.frac (101649921297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25989659636683470445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (73853502214278818851661 : Int) * (101649921297 : Int) * (28575932972474047351054737080320000 : Int) = (7507202687589257165885460567724317 : Int) * 25989659636683470445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.hi) - (1 : Rat))) = N3.frac (7507202687589257165885460567724317) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5197931927336694089 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4691947870570000000 : Int) * (1388929918597 : Int) * (44649895269490698986023026688 : Int) = (50912396671344981187424140625 : Int) * 5197931927336694089 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G021082Y * q11EdgeS005G021082F02AtanValue.hi) = N3.frac (50912396671344981187424140625) (44649895269490698986023026688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (44649895269490698986023026688 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (28575932972474047351054737080320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7507202687589257165885460567724317 : Int) * 44649895269490698986023026688 + (50912396671344981187424140625 : Int) * 28575932972474047351054737080320000) * (28575932972474047351054737080320000 : Int) = (40091136557250045125836910567724317 : Int) * 28575932972474047351054737080320000 * 44649895269490698986023026688 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F02AtanValue.hi)) = N3.frac (40091136557250045125836910567724317) (28575932972474047351054737080320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1785995810779627959440921067520000 : Nat) := by decide +kernel
  have hInt79 : (1542580284527 : Int) * 1785995810779627959440921067520000 ≤ (2505696034820579509057308234304541 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2505696034820579509057308234304541 : Int) * 1099511627776 < ((1542580284527 : Int)+1) * 1785995810779627959440921067520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F02AtanValue.lo))) = N3.frac (1542580284527) 1099511627776 := root129_rdn_cert (1542580284527 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (28575932972474047351054737080320000 : Nat) := by decide +kernel
  have hInt83 : ((1542580284533 : Int)-1) * 28575932972474047351054737080320000 < (40091136557250045125836910567724317 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (40091136557250045125836910567724317 : Int) * 1099511627776 ≤ (1542580284533 : Int) * 28575932972474047351054737080320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F02AtanValue.hi))) = N3.frac (1542580284533) 1099511627776 := root129_rup_cert (1542580284533 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G021082F02.g.lo = N3.frac (1542580284527) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1542580284527 : Int) * 1099511627776 = (1542580284527 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F02AtanValue.lo))) = q11EdgeS005G021082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G021082F02.g.hi = N3.frac (1542580284533) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1542580284533 : Int) * 1099511627776 = (1542580284533 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G021082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G021082Y * q11EdgeS005G021082F02AtanValue.hi))) = q11EdgeS005G021082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G021082F02.l.lo = N3.frac (75072596817) (68719476736) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (75072596817 : Int) * 68719476736 = (75072596817 : Int) * 68719476736 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.lo) = q11EdgeS005G021082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G021082F02.l.hi = N3.frac (1201161549073) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1201161549073 : Int) * 1099511627776 = (1201161549073 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G021082F02LogValue.hi) = q11EdgeS005G021082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G021082F02.a.lo = N3.frac (1388929918595) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1388929918595 : Int) * 1099511627776 = (1388929918595 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G021082F02AtanValue.lo = q11EdgeS005G021082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G021082F02.a.hi = N3.frac (1388929918597) (1099511627776) := by simp only [q11EdgeS005G021082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1388929918597 : Int) * 1099511627776 = (1388929918597 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G021082F02AtanValue.hi = q11EdgeS005G021082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G021082F02_exact : edge (q11EdgeS005G021082X + frequencyEdge 2) q11EdgeS005G021082Y = q11EdgeS005G021082F02 := by
  rw [q11EdgeS005G021082F02U_exact]
  exact q11EdgeS005G021082F02AtU_exact

end Li2Lean.P0.Q11Data
end
