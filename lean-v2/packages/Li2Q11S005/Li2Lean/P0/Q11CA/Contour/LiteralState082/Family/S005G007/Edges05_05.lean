/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G007.Coordinates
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

def q11EdgeS005G007082P05U : Rat := ((555314016521630533 : Rat) / 1952093233982022500)
def q11EdgeS005G007082P05LogArgument : Rat := ((5301245785270509940818999468957864089 : Rat) / 3810667994158391243771853190506250000)
def q11EdgeS005G007082P05AtanArgument : Rat := ((555314016521630533 : Rat) / 2234473568500000000)
theorem q11EdgeS005G007082P05U_exact : q11EdgeS005G007082X - pinnedEdge 5 = q11EdgeS005G007082P05U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (28 : Int) * 3904186467964045000) * (1952093233982022500 : Int) = (555314016521630533 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 5) = N3.frac (555314016521630533) (1952093233982022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P05U = N3.frac (555314016521630533) (1952093233982022500) := by simp only [q11EdgeS005G007082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (555314016521630533 : Int) * 1952093233982022500 = (555314016521630533 : Int) * 1952093233982022500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 5) = q11EdgeS005G007082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P05LogArgument_exact : q11EdgeS005G007082P05U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P05LogArgument := by
  have hBridge1 : q11EdgeS005G007082P05U = N3.frac (555314016521630533) (1952093233982022500) := by simp only [q11EdgeS005G007082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (555314016521630533 : Int) * (555314016521630533 : Int) * (3810667994158391243771853190506250000 : Int) = (308373656945385748568999468957864089 : Int) * 1952093233982022500 * 1952093233982022500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P05U * q11EdgeS005G007082P05U) = N3.frac (308373656945385748568999468957864089) (3810667994158391243771853190506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05U ^ 2) = (q11EdgeS005G007082P05U * q11EdgeS005G007082P05U) := pow_two q11EdgeS005G007082P05U
  have hBridge8 : (q11EdgeS005G007082P05U ^ 2) = N3.frac (308373656945385748568999468957864089) (3810667994158391243771853190506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (893789427400000 : Int) * (893789427400000 : Int) * (609706879065342599003496510481 : Int) = (798859540532019870760000000000 : Int) * 780837293592809 * 780837293592809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G007082Y * q11EdgeS005G007082Y) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G007082Y ^ 2) = (q11EdgeS005G007082Y * q11EdgeS005G007082Y) := pow_two q11EdgeS005G007082Y
  have hBridge16 : (q11EdgeS005G007082Y ^ 2) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := hBridge15.trans hBridge14
  have hInt17 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((308373656945385748568999468957864089 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 3810667994158391243771853190506250000) * (3810667994158391243771853190506250000 : Int) = (5301245785270509940818999468957864089 : Int) * 3810667994158391243771853190506250000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P05U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (5301245785270509940818999468957864089) (3810667994158391243771853190506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P05LogArgument = N3.frac (5301245785270509940818999468957864089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5301245785270509940818999468957864089 : Int) * 3810667994158391243771853190506250000 = (5301245785270509940818999468957864089 : Int) * 3810667994158391243771853190506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P05U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P05AtanArgument_exact : q11EdgeS005G007082P05U / q11EdgeS005G007082Y = q11EdgeS005G007082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P05U = N3.frac (555314016521630533) (1952093233982022500) := by simp only [q11EdgeS005G007082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (555314016521630533 : Int) * 780837293592809 * (2234473568500000000 : Int) = (555314016521630533 : Int) * 1952093233982022500 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P05U / q11EdgeS005G007082Y) = N3.frac (555314016521630533) (2234473568500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P05AtanArgument = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (555314016521630533 : Int) * 2234473568500000000 = (555314016521630533 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P05U / q11EdgeS005G007082Y) = q11EdgeS005G007082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P05LogK : Int := 1
def q11EdgeS005G007082P05LogDown : Rat := ((764797850605 : Rat) / 1099511627776)
def q11EdgeS005G007082P05LogUp : Rat := ((382398925303 : Rat) / 549755813888)
def q11EdgeS005G007082P05LogY : Rat := ((-334713777171 : Rat) / 1864309478381)
theorem q11EdgeS005G007082P05LogK_exact : logRed q11EdgeS005G007082P05LogArgument = q11EdgeS005G007082P05LogK := by
  have hBridge1 : q11EdgeS005G007082P05LogArgument = N3.frac (5301245785270509940818999468957864089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3810667994158391243771853190506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (155132476428409216078625560339168809 : Int) * 5301245785270509940818999468957864089 + (-215813969646629373856191993717461480 : Int) * 3810667994158391243771853190506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P05LogArgument.num = (5301245785270509940818999468957864089 : Int) ∧ q11EdgeS005G007082P05LogArgument.den = (3810667994158391243771853190506250000 : Nat) := N3.canonical hInt2 (155132476428409216078625560339168809) (-215813969646629373856191993717461480) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 5301245785270509940818999468957864089 := by decide +kernel
  have hInt6 : (5301245785270509940818999468957864089 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5301245785270509940818999468957864089 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3810667994158391243771853190506250000 := by decide +kernel
  have hInt9 : (3810667994158391243771853190506250000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3810667994158391243771853190506250000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5301245785270509940818999468957864089 : Int) * 1 * (3810667994158391243771853190506250000 : Int) = (5301245785270509940818999468957864089 : Int) * 3810667994158391243771853190506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P05LogArgument / pow2z (0 : Int)) = N3.frac (5301245785270509940818999468957864089) (3810667994158391243771853190506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3810667994158391243771853190506250000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3810667994158391243771853190506250000 < (5301245785270509940818999468957864089 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G007082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (121 : Int) - 121 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5301245785270509940818999468957864089 : Int) - (Nat.log2 3810667994158391243771853190506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G007082P05LogArgument (0) he hBridge42
theorem q11EdgeS005G007082P05LogDown_exact : rdn (q11EdgeS005G007082P05LogArgument / pow2z q11EdgeS005G007082P05LogK) = q11EdgeS005G007082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogArgument = N3.frac (5301245785270509940818999468957864089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7621335988316782487543706381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5301245785270509940818999468957864089 : Int) * 1 * (7621335988316782487543706381012500000 : Int) = (5301245785270509940818999468957864089 : Int) * 3810667994158391243771853190506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P05LogArgument / pow2z q11EdgeS005G007082P05LogK) = N3.frac (5301245785270509940818999468957864089) (7621335988316782487543706381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7621335988316782487543706381012500000 : Nat) := by decide +kernel
  have hInt17 : (764797850605 : Int) * 7621335988316782487543706381012500000 ≤ (5301245785270509940818999468957864089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5301245785270509940818999468957864089 : Int) * 1099511627776 < ((764797850605 : Int)+1) * 7621335988316782487543706381012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P05LogArgument / pow2z q11EdgeS005G007082P05LogK)) = N3.frac (764797850605) 1099511627776 := root129_rdn_cert (764797850605 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P05LogDown = N3.frac (764797850605) (1099511627776) := by simp only [q11EdgeS005G007082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (764797850605 : Int) * 1099511627776 = (764797850605 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P05LogArgument / pow2z q11EdgeS005G007082P05LogK)) = q11EdgeS005G007082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P05LogUp_exact : rup (q11EdgeS005G007082P05LogArgument / pow2z q11EdgeS005G007082P05LogK) = q11EdgeS005G007082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogArgument = N3.frac (5301245785270509940818999468957864089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7621335988316782487543706381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5301245785270509940818999468957864089 : Int) * 1 * (7621335988316782487543706381012500000 : Int) = (5301245785270509940818999468957864089 : Int) * 3810667994158391243771853190506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P05LogArgument / pow2z q11EdgeS005G007082P05LogK) = N3.frac (5301245785270509940818999468957864089) (7621335988316782487543706381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7621335988316782487543706381012500000 : Nat) := by decide +kernel
  have hInt17 : ((764797850606 : Int)-1) * 7621335988316782487543706381012500000 < (5301245785270509940818999468957864089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5301245785270509940818999468957864089 : Int) * 1099511627776 ≤ (764797850606 : Int) * 7621335988316782487543706381012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P05LogArgument / pow2z q11EdgeS005G007082P05LogK)) = N3.frac (764797850606) 1099511627776 := root129_rup_cert (764797850606 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P05LogUp = N3.frac (382398925303) (549755813888) := by simp only [q11EdgeS005G007082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (764797850606 : Int) * 549755813888 = (382398925303 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P05LogArgument / pow2z q11EdgeS005G007082P05LogK)) = q11EdgeS005G007082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P05LogY_exact : logCoordinate q11EdgeS005G007082P05LogDown = q11EdgeS005G007082P05LogY := by
  have hBridge1 : q11EdgeS005G007082P05LogDown = N3.frac (764797850605) (1099511627776) := by simp only [q11EdgeS005G007082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((764797850605 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-334713777171 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P05LogDown - (1 : Rat)) = N3.frac (-334713777171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((764797850605 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1864309478381 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P05LogDown + (1 : Rat)) = N3.frac (1864309478381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-334713777171 : Int) * 1099511627776 * (1864309478381 : Int) = (-334713777171 : Int) * 1099511627776 * (1864309478381 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P05LogDown - (1 : Rat)) / (q11EdgeS005G007082P05LogDown + (1 : Rat))) = N3.frac (-334713777171) (1864309478381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P05LogDown = ((q11EdgeS005G007082P05LogDown - (1 : Rat)) / (q11EdgeS005G007082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P05LogDown = N3.frac (-334713777171) (1864309478381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-334713777171 : Int) * 1864309478381 = (-334713777171 : Int) * 1864309478381 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P05LogDown = q11EdgeS005G007082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P05LogH0 : Rat := ((28201718867758509516730186469948237817179220803757529222918423165017231143316157904956792279118182902606638223658189746906676 : Rat) / 27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055)
def q11EdgeS005G007082P05LogH1 : Rat := ((8185033982579248820070047734292103415990271433899476305951806197863895530273024094018376941423063543 : Rat) / 24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765)
def q11EdgeS005G007082P05LogH2 : Rat := ((472757080576300725010884926945685167018096284981552808735185245626556234656 : Rat) / 2309248844678767305034332460255105585078346730110891749226642568258008195455)
def q11EdgeS005G007082P05LogH3 : Rat := ((19471550710558331741582886961323972106398136509793 : Rat) / 132881559238891720799545734513400948653485972787131)
def q11EdgeS005G007082P05LogH4 : Rat := ((39240447956646299937061940 : Rat) / 344089333286942394331734939)
def q11EdgeS005G007082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P05LogP1 : Rat := ((112033312628077840763241 : Rat) / 3475649831181236306381161)
def q11EdgeS005G007082P05LogP2 : Rat := ((12551463138420625783510768226199117941416824081 : Rat) / 12080141748990156436322339501218268059407815707921)
def q11EdgeS005G007082P05LogP3 : Rat := ((1406181993726473022037945282832500122339864432598552657179383268406521 : Rat) / 41986342630523041909715135641001919728697213274743486349575319422872876281)
def q11EdgeS005G007082P05LogP4 : Rat := ((157539226915131745077432477284153797039029356268334645184331895125406974398709616756501494561 : Rat) / 145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241)
def q11EdgeS005G007082P05LogP5 : Rat := ((17649641460168649793730663740105006322783276514876273011817441970277580148393448460169139395315607295493585450232201 : Rat) / 507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801)
def q11EdgeS005G007082P05LogP6 : Rat := ((1977347799480558613507864690625652346990610794234954368123771334301277780199812476960515895701207872862195922406456958336799955146515323441 : Rat) / 1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961)
theorem q11EdgeS005G007082P05LogH6_exact : hsum (q11EdgeS005G007082P05LogY ^ 2) 6 0 = q11EdgeS005G007082P05LogH6 := by
  have hBridge1 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge8 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P05LogH5_exact : hsum (q11EdgeS005G007082P05LogY ^ 2) 5 1 = q11EdgeS005G007082P05LogH5 := by
  have hBridge1 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge8 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112033312628077840763241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3475649831181236306381161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH6)) = q11EdgeS005G007082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 5 0 q11EdgeS005G007082P05LogH6 q11EdgeS005G007082P05LogH5 q11EdgeS005G007082P05LogH6_exact hBridge32
theorem q11EdgeS005G007082P05LogH4_exact : hsum (q11EdgeS005G007082P05LogY ^ 2) 4 2 = q11EdgeS005G007082P05LogH4 := by
  have hBridge1 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge8 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogH4 = N3.frac (39240447956646299937061940) (344089333286942394331734939) := by simp only [q11EdgeS005G007082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38232148142993599370192771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112033312628077840763241 : Int) * (1 : Int) * (38232148142993599370192771 : Int) = (112033312628077840763241 : Int) * 3475649831181236306381161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH5) = N3.frac (112033312628077840763241) (38232148142993599370192771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38232148142993599370192771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (344089333286942394331734939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38232148142993599370192771 + (112033312628077840763241 : Int) * 9) * (344089333286942394331734939 : Int) = (39240447956646299937061940 : Int) * 9 * 38232148142993599370192771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH5)) = N3.frac (39240447956646299937061940) (344089333286942394331734939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344089333286942394331734939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (344089333286942394331734939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39240447956646299937061940 : Int) * 344089333286942394331734939 = (39240447956646299937061940 : Int) * 344089333286942394331734939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH5)) = q11EdgeS005G007082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 4 1 q11EdgeS005G007082P05LogH5 q11EdgeS005G007082P05LogH4 q11EdgeS005G007082P05LogH5_exact hBridge32
theorem q11EdgeS005G007082P05LogH3_exact : hsum (q11EdgeS005G007082P05LogY ^ 2) 3 3 = q11EdgeS005G007082P05LogH3 := by
  have hBridge1 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge8 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogH3 = N3.frac (19471550710558331741582886961323972106398136509793) (132881559238891720799545734513400948653485972787131) := by simp only [q11EdgeS005G007082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P05LogH4 = N3.frac (39240447956646299937061940) (344089333286942394331734939) := by simp only [q11EdgeS005G007082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (344089333286942394331734939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (132881559238891720799545734513400948653485972787131 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112033312628077840763241 : Int) * (39240447956646299937061940 : Int) * (132881559238891720799545734513400948653485972787131 : Int) = (488470819288085913076353459409550870185854683060 : Int) * 3475649831181236306381161 * 344089333286942394331734939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH4) = N3.frac (488470819288085913076353459409550870185854683060) (132881559238891720799545734513400948653485972787131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (132881559238891720799545734513400948653485972787131 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (132881559238891720799545734513400948653485972787131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 132881559238891720799545734513400948653485972787131 + (488470819288085913076353459409550870185854683060 : Int) * 7) * (132881559238891720799545734513400948653485972787131 : Int) = (19471550710558331741582886961323972106398136509793 : Int) * 7 * 132881559238891720799545734513400948653485972787131 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH4)) = N3.frac (19471550710558331741582886961323972106398136509793) (132881559238891720799545734513400948653485972787131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (132881559238891720799545734513400948653485972787131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (132881559238891720799545734513400948653485972787131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19471550710558331741582886961323972106398136509793 : Int) * 132881559238891720799545734513400948653485972787131 = (19471550710558331741582886961323972106398136509793 : Int) * 132881559238891720799545734513400948653485972787131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH4)) = q11EdgeS005G007082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 3 2 q11EdgeS005G007082P05LogH4 q11EdgeS005G007082P05LogH3 q11EdgeS005G007082P05LogH4_exact hBridge32
theorem q11EdgeS005G007082P05LogH2_exact : hsum (q11EdgeS005G007082P05LogY ^ 2) 2 4 = q11EdgeS005G007082P05LogH2 := by
  have hBridge1 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge8 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogH2 = N3.frac (472757080576300725010884926945685167018096284981552808735185245626556234656) (2309248844678767305034332460255105585078346730110891749226642568258008195455) := by simp only [q11EdgeS005G007082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P05LogH3 = N3.frac (19471550710558331741582886961323972106398136509793) (132881559238891720799545734513400948653485972787131) := by simp only [q11EdgeS005G007082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (132881559238891720799545734513400948653485972787131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (461849768935753461006866492051021117015669346022178349845328513651601639091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112033312628077840763241 : Int) * (19471550710558331741582886961323972106398136509793 : Int) * (461849768935753461006866492051021117015669346022178349845328513651601639091 : Int) = (2181462328109452800803686978932810000485387791874891777971346394990919113 : Int) * 3475649831181236306381161 * 132881559238891720799545734513400948653485972787131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH3) = N3.frac (2181462328109452800803686978932810000485387791874891777971346394990919113) (461849768935753461006866492051021117015669346022178349845328513651601639091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (461849768935753461006866492051021117015669346022178349845328513651601639091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2309248844678767305034332460255105585078346730110891749226642568258008195455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 461849768935753461006866492051021117015669346022178349845328513651601639091 + (2181462328109452800803686978932810000485387791874891777971346394990919113 : Int) * 5) * (2309248844678767305034332460255105585078346730110891749226642568258008195455 : Int) = (472757080576300725010884926945685167018096284981552808735185245626556234656 : Int) * 5 * 461849768935753461006866492051021117015669346022178349845328513651601639091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH3)) = N3.frac (472757080576300725010884926945685167018096284981552808735185245626556234656) (2309248844678767305034332460255105585078346730110891749226642568258008195455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2309248844678767305034332460255105585078346730110891749226642568258008195455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2309248844678767305034332460255105585078346730110891749226642568258008195455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (472757080576300725010884926945685167018096284981552808735185245626556234656 : Int) * 2309248844678767305034332460255105585078346730110891749226642568258008195455 = (472757080576300725010884926945685167018096284981552808735185245626556234656 : Int) * 2309248844678767305034332460255105585078346730110891749226642568258008195455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH3)) = q11EdgeS005G007082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 2 3 q11EdgeS005G007082P05LogH3 q11EdgeS005G007082P05LogH2 q11EdgeS005G007082P05LogH3_exact hBridge32
theorem q11EdgeS005G007082P05LogH1_exact : hsum (q11EdgeS005G007082P05LogY ^ 2) 1 5 = q11EdgeS005G007082P05LogH1 := by
  have hBridge1 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge8 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogH1 = N3.frac (8185033982579248820070047734292103415990271433899476305951806197863895530273024094018376941423063543) (24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765) := by simp only [q11EdgeS005G007082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P05LogH2 = N3.frac (472757080576300725010884926945685167018096284981552808735185245626556234656) (2309248844678767305034332460255105585078346730110891749226642568258008195455) := by simp only [q11EdgeS005G007082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2309248844678767305034332460255105585078346730110891749226642568258008195455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8026140357163222564155446206568073186691430283032188101325399332054864814810196286326780851017823255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112033312628077840763241 : Int) * (472757080576300725010884926945685167018096284981552808735185245626556234656 : Int) * (8026140357163222564155446206568073186691430283032188101325399332054864814810196286326780851017823255 : Int) = (52964541805342085304867175908010076432947050289096068208802288603010238487609269230532030135080096 : Int) * 3475649831181236306381161 * 2309248844678767305034332460255105585078346730110891749226642568258008195455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH2) = N3.frac (52964541805342085304867175908010076432947050289096068208802288603010238487609269230532030135080096) (8026140357163222564155446206568073186691430283032188101325399332054864814810196286326780851017823255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8026140357163222564155446206568073186691430283032188101325399332054864814810196286326780851017823255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8026140357163222564155446206568073186691430283032188101325399332054864814810196286326780851017823255 + (52964541805342085304867175908010076432947050289096068208802288603010238487609269230532030135080096 : Int) * 3) * (24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765 : Int) = (8185033982579248820070047734292103415990271433899476305951806197863895530273024094018376941423063543 : Int) * 3 * 8026140357163222564155446206568073186691430283032188101325399332054864814810196286326780851017823255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH2)) = N3.frac (8185033982579248820070047734292103415990271433899476305951806197863895530273024094018376941423063543) (24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8185033982579248820070047734292103415990271433899476305951806197863895530273024094018376941423063543 : Int) * 24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765 = (8185033982579248820070047734292103415990271433899476305951806197863895530273024094018376941423063543 : Int) * 24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH2)) = q11EdgeS005G007082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 1 4 q11EdgeS005G007082P05LogH2 q11EdgeS005G007082P05LogH1 q11EdgeS005G007082P05LogH2_exact hBridge32
theorem q11EdgeS005G007082P05LogH0_exact : hsum (q11EdgeS005G007082P05LogY ^ 2) 0 6 = q11EdgeS005G007082P05LogH0 := by
  have hBridge1 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge8 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P05LogH0 = N3.frac (28201718867758509516730186469948237817179220803757529222918423165017231143316157904956792279118182902606638223658189746906676) (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055) := by simp only [q11EdgeS005G007082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P05LogH1 = N3.frac (8185033982579248820070047734292103415990271433899476305951806197863895530273024094018376941423063543) (24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765) := by simp only [q11EdgeS005G007082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (112033312628077840763241 : Int) * (8185033982579248820070047734292103415990271433899476305951806197863895530273024094018376941423063543 : Int) * (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 : Int) = (305665490347247339378888423100250999823355137953125950720807591861026439187471262137350409757396031375409575806289187207621 : Int) * 3475649831181236306381161 * 24078421071489667692466338619704219560074290849096564303976197996164594444430588858980342553053469765 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH1) = N3.frac (305665490347247339378888423100250999823355137953125950720807591861026439187471262137350409757396031375409575806289187207621) (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 + (305665490347247339378888423100250999823355137953125950720807591861026439187471262137350409757396031375409575806289187207621 : Int) * 1) * (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 : Int) = (28201718867758509516730186469948237817179220803757529222918423165017231143316157904956792279118182902606638223658189746906676 : Int) * 1 * 27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH1)) = N3.frac (28201718867758509516730186469948237817179220803757529222918423165017231143316157904956792279118182902606638223658189746906676) (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28201718867758509516730186469948237817179220803757529222918423165017231143316157904956792279118182902606638223658189746906676 : Int) * 27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 = (28201718867758509516730186469948237817179220803757529222918423165017231143316157904956792279118182902606638223658189746906676 : Int) * 27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P05LogY ^ 2) * q11EdgeS005G007082P05LogH1)) = q11EdgeS005G007082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 0 5 q11EdgeS005G007082P05LogH1 q11EdgeS005G007082P05LogH0 q11EdgeS005G007082P05LogH1_exact hBridge32
theorem q11EdgeS005G007082P05LogP0_exact : (q11EdgeS005G007082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P05LogP0 := by
  have hBridge1 : q11EdgeS005G007082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P05LogP1_exact : (q11EdgeS005G007082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P05LogP1 := by
  have hBridge1 : q11EdgeS005G007082P05LogP1 = N3.frac (112033312628077840763241) (3475649831181236306381161) := by simp only [q11EdgeS005G007082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge10 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (112033312628077840763241 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1 * 3475649831181236306381161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P05LogP0 * (q11EdgeS005G007082P05LogY ^ 2)) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (112033312628077840763241 : Int) * 3475649831181236306381161 = (112033312628077840763241 : Int) * 3475649831181236306381161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P05LogP0 * (q11EdgeS005G007082P05LogY ^ 2)) = q11EdgeS005G007082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 0 q11EdgeS005G007082P05LogP0 q11EdgeS005G007082P05LogP1 q11EdgeS005G007082P05LogP0_exact hBridge19
theorem q11EdgeS005G007082P05LogP2_exact : (q11EdgeS005G007082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P05LogP2 := by
  have hBridge1 : q11EdgeS005G007082P05LogP2 = N3.frac (12551463138420625783510768226199117941416824081) (12080141748990156436322339501218268059407815707921) := by simp only [q11EdgeS005G007082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P05LogP1 = N3.frac (112033312628077840763241) (3475649831181236306381161) := by simp only [q11EdgeS005G007082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge10 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge9.trans hBridge8
  have hInt11 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12080141748990156436322339501218268059407815707921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (112033312628077840763241 : Int) * (112033312628077840763241 : Int) * (12080141748990156436322339501218268059407815707921 : Int) = (12551463138420625783510768226199117941416824081 : Int) * 3475649831181236306381161 * 3475649831181236306381161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P05LogP1 * (q11EdgeS005G007082P05LogY ^ 2)) = N3.frac (12551463138420625783510768226199117941416824081) (12080141748990156436322339501218268059407815707921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12080141748990156436322339501218268059407815707921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12080141748990156436322339501218268059407815707921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12551463138420625783510768226199117941416824081 : Int) * 12080141748990156436322339501218268059407815707921 = (12551463138420625783510768226199117941416824081 : Int) * 12080141748990156436322339501218268059407815707921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P05LogP1 * (q11EdgeS005G007082P05LogY ^ 2)) = q11EdgeS005G007082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 1 q11EdgeS005G007082P05LogP1 q11EdgeS005G007082P05LogP2 q11EdgeS005G007082P05LogP1_exact hBridge19
theorem q11EdgeS005G007082P05LogP3_exact : (q11EdgeS005G007082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P05LogP3 := by
  have hBridge1 : q11EdgeS005G007082P05LogP3 = N3.frac (1406181993726473022037945282832500122339864432598552657179383268406521) (41986342630523041909715135641001919728697213274743486349575319422872876281) := by simp only [q11EdgeS005G007082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P05LogP2 = N3.frac (12551463138420625783510768226199117941416824081) (12080141748990156436322339501218268059407815707921) := by simp only [q11EdgeS005G007082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge10 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge9.trans hBridge8
  have hInt11 : (12080141748990156436322339501218268059407815707921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41986342630523041909715135641001919728697213274743486349575319422872876281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12551463138420625783510768226199117941416824081 : Int) * (112033312628077840763241 : Int) * (41986342630523041909715135641001919728697213274743486349575319422872876281 : Int) = (1406181993726473022037945282832500122339864432598552657179383268406521 : Int) * 12080141748990156436322339501218268059407815707921 * 3475649831181236306381161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P05LogP2 * (q11EdgeS005G007082P05LogY ^ 2)) = N3.frac (1406181993726473022037945282832500122339864432598552657179383268406521) (41986342630523041909715135641001919728697213274743486349575319422872876281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41986342630523041909715135641001919728697213274743486349575319422872876281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41986342630523041909715135641001919728697213274743486349575319422872876281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1406181993726473022037945282832500122339864432598552657179383268406521 : Int) * 41986342630523041909715135641001919728697213274743486349575319422872876281 = (1406181993726473022037945282832500122339864432598552657179383268406521 : Int) * 41986342630523041909715135641001919728697213274743486349575319422872876281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P05LogP2 * (q11EdgeS005G007082P05LogY ^ 2)) = q11EdgeS005G007082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 2 q11EdgeS005G007082P05LogP2 q11EdgeS005G007082P05LogP3 q11EdgeS005G007082P05LogP2_exact hBridge19
theorem q11EdgeS005G007082P05LogP4_exact : (q11EdgeS005G007082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P05LogP4 := by
  have hBridge1 : q11EdgeS005G007082P05LogP4 = N3.frac (157539226915131745077432477284153797039029356268334645184331895125406974398709616756501494561) (145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241) := by simp only [q11EdgeS005G007082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P05LogP3 = N3.frac (1406181993726473022037945282832500122339864432598552657179383268406521) (41986342630523041909715135641001919728697213274743486349575319422872876281) := by simp only [q11EdgeS005G007082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge10 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge9.trans hBridge8
  have hInt11 : (41986342630523041909715135641001919728697213274743486349575319422872876281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1406181993726473022037945282832500122339864432598552657179383268406521 : Int) * (112033312628077840763241 : Int) * (145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241 : Int) = (157539226915131745077432477284153797039029356268334645184331895125406974398709616756501494561 : Int) * 41986342630523041909715135641001919728697213274743486349575319422872876281 * 3475649831181236306381161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P05LogP3 * (q11EdgeS005G007082P05LogY ^ 2)) = N3.frac (157539226915131745077432477284153797039029356268334645184331895125406974398709616756501494561) (145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (157539226915131745077432477284153797039029356268334645184331895125406974398709616756501494561 : Int) * 145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241 = (157539226915131745077432477284153797039029356268334645184331895125406974398709616756501494561 : Int) * 145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P05LogP3 * (q11EdgeS005G007082P05LogY ^ 2)) = q11EdgeS005G007082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 3 q11EdgeS005G007082P05LogP3 q11EdgeS005G007082P05LogP4 q11EdgeS005G007082P05LogP3_exact hBridge19
theorem q11EdgeS005G007082P05LogP5_exact : (q11EdgeS005G007082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P05LogP5 := by
  have hBridge1 : q11EdgeS005G007082P05LogP5 = N3.frac (17649641460168649793730663740105006322783276514876273011817441970277580148393448460169139395315607295493585450232201) (507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801) := by simp only [q11EdgeS005G007082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P05LogP4 = N3.frac (157539226915131745077432477284153797039029356268334645184331895125406974398709616756501494561) (145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241) := by simp only [q11EdgeS005G007082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge10 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge9.trans hBridge8
  have hInt11 : (145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (157539226915131745077432477284153797039029356268334645184331895125406974398709616756501494561 : Int) * (112033312628077840763241 : Int) * (507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801 : Int) = (17649641460168649793730663740105006322783276514876273011817441970277580148393448460169139395315607295493585450232201 : Int) * 145929824675694955711917203755783148848935096055130692751370896946452087542003568842305106382142241 * 3475649831181236306381161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P05LogP4 * (q11EdgeS005G007082P05LogY ^ 2)) = N3.frac (17649641460168649793730663740105006322783276514876273011817441970277580148393448460169139395315607295493585450232201) (507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17649641460168649793730663740105006322783276514876273011817441970277580148393448460169139395315607295493585450232201 : Int) * 507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801 = (17649641460168649793730663740105006322783276514876273011817441970277580148393448460169139395315607295493585450232201 : Int) * 507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P05LogP4 * (q11EdgeS005G007082P05LogY ^ 2)) = q11EdgeS005G007082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 4 q11EdgeS005G007082P05LogP4 q11EdgeS005G007082P05LogP5 q11EdgeS005G007082P05LogP4_exact hBridge19
theorem q11EdgeS005G007082P05LogP6_exact : (q11EdgeS005G007082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P05LogP6 := by
  have hBridge1 : q11EdgeS005G007082P05LogP6 = N3.frac (1977347799480558613507864690625652346990610794234954368123771334301277780199812476960515895701207872862195922406456958336799955146515323441) (1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961) := by simp only [q11EdgeS005G007082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P05LogP5 = N3.frac (17649641460168649793730663740105006322783276514876273011817441970277580148393448460169139395315607295493585450232201) (507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801) := by simp only [q11EdgeS005G007082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge10 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge9.trans hBridge8
  have hInt11 : (507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17649641460168649793730663740105006322783276514876273011817441970277580148393448460169139395315607295493585450232201 : Int) * (112033312628077840763241 : Int) * (1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961 : Int) = (1977347799480558613507864690625652346990610794234954368123771334301277780199812476960515895701207872862195922406456958336799955146515323441 : Int) * 507200970498386585042750873579054305770106648469170968585411192239203721893248848051262579442923397658749611779125464721801 * 3475649831181236306381161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P05LogP5 * (q11EdgeS005G007082P05LogY ^ 2)) = N3.frac (1977347799480558613507864690625652346990610794234954368123771334301277780199812476960515895701207872862195922406456958336799955146515323441) (1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1977347799480558613507864690625652346990610794234954368123771334301277780199812476960515895701207872862195922406456958336799955146515323441 : Int) * 1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961 = (1977347799480558613507864690625652346990610794234954368123771334301277780199812476960515895701207872862195922406456958336799955146515323441 : Int) * 1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P05LogP5 * (q11EdgeS005G007082P05LogY ^ 2)) = q11EdgeS005G007082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05LogY ^ 2) 5 q11EdgeS005G007082P05LogP5 q11EdgeS005G007082P05LogP6 q11EdgeS005G007082P05LogP5_exact hBridge19
def q11EdgeS005G007082P05LogPositive : QI := ⟨((362989850751 : Rat) / 1099511627776), ((362989851669 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P05LogPositive_exact : logPos q11EdgeS005G007082P05LogArgument q11EdgeS005G007082P05LogK = q11EdgeS005G007082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P05LogArgument q11EdgeS005G007082P05LogK q11EdgeS005G007082P05LogDown q11EdgeS005G007082P05LogUp q11EdgeS005G007082P05LogY q11EdgeS005G007082P05LogH0 q11EdgeS005G007082P05LogP6 q11EdgeS005G007082P05LogPositive
    q11EdgeS005G007082P05LogDown_exact q11EdgeS005G007082P05LogUp_exact q11EdgeS005G007082P05LogY_exact q11EdgeS005G007082P05LogH0_exact q11EdgeS005G007082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P05LogDown = N3.frac (764797850605) (1099511627776) := by simp only [q11EdgeS005G007082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P05LogUp = N3.frac (382398925303) (549755813888) := by simp only [q11EdgeS005G007082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P05LogY = N3.frac (-334713777171) (1864309478381) := by simp only [q11EdgeS005G007082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P05LogH0 = N3.frac (28201718867758509516730186469948237817179220803757529222918423165017231143316157904956792279118182902606638223658189746906676) (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055) := by simp only [q11EdgeS005G007082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P05LogP6 = N3.frac (1977347799480558613507864690625652346990610794234954368123771334301277780199812476960515895701207872862195922406456958336799955146515323441) (1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961) := by simp only [q11EdgeS005G007082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (764797850605 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1864309478381 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-334713777171 : Int) * 1 < (0 : Int) * 1864309478381 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G007082P05LogY) = N3.frac (334713777171) (1864309478381) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-334713777171) (1864309478381))
  have hInt18 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-334713777171 : Int) * (28201718867758509516730186469948237817179220803757529222918423165017231143316157904956792279118182902606638223658189746906676 : Int) * (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 : Int) = (-9439503844942108170621910530631533560643441147880305155833437877566262067279326043003557967295696708437500301458938583415358037196293596 : Int) * 1864309478381 * 27896053377411262177351298046847986817355865665804403272197615573156204704128686642819441869360786871231228647851900559699055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0) = N3.frac (-9439503844942108170621910530631533560643441147880305155833437877566262067279326043003557967295696708437500301458938583415358037196293596) (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-9439503844942108170621910530631533560643441147880305155833437877566262067279326043003557967295696708437500301458938583415358037196293596 : Int) * (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 : Int) = (-18879007689884216341243821061263067121286882295760610311666875755132524134558652086007115934591393416875000602917877166830716074392587192 : Int) * 1 * 52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) = N3.frac (-18879007689884216341243821061263067121286882295760610311666875755132524134558652086007115934591393416875000602917877166830716074392587192) (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3286503496279348222024953966756751731466250254291556024369098801351522398071494660900442969576578334128360696364314682131363160335089279339273005371014069314141 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (334713777171 : Int) * (1977347799480558613507864690625652346990610794234954368123771334301277780199812476960515895701207872862195922406456958336799955146515323441 : Int) * (3286503496279348222024953966756751731466250254291556024369098801351522398071494660900442969576578334128360696364314682131363160335089279339273005371014069314141 : Int) = (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411 : Int) * 1864309478381 * 1762852967487676550562571994279381012536914264679285018110223440837716573102314425152786340977539533924913154327117984180913555577686772165932390961 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) = N3.frac (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411) (3286503496279348222024953966756751731466250254291556024369098801351522398071494660900442969576578334128360696364314682131363160335089279339273005371014069314141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1864309478381 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-334713777171 : Int) * (-334713777171 : Int) * (3475649831181236306381161 : Int) = (112033312628077840763241 : Int) * 1864309478381 * 1864309478381 := by decide +kernel
  have hBridge37 : (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) = N3.frac (112033312628077840763241) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G007082P05LogY ^ 2) = (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogY) := pow_two q11EdgeS005G007082P05LogY
  have hBridge39 : (q11EdgeS005G007082P05LogY ^ 2) = N3.frac (112033312628077840763241) (3475649831181236306381161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3475649831181236306381161 - (112033312628077840763241 : Int) * 1) * (3475649831181236306381161 : Int) = (3363616518553158465617920 : Int) * 1 * 3475649831181236306381161 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2)) = N3.frac (3363616518553158465617920) (3475649831181236306381161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3286503496279348222024953966756751731466250254291556024369098801351522398071494660900442969576578334128360696364314682131363160335089279339273005371014069314141 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3475649831181236306381161 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3180567083943241525770237222384351040555879117685554930843240266982774454735857497723885660479534728355690218717120563876326347443243052695391988687505478123520 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3363616518553158465617920 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411 : Int) * 3475649831181236306381161 * (3180567083943241525770237222384351040555879117685554930843240266982774454735857497723885660479534728355690218717120563876326347443243052695391988687505478123520 : Int) = (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411 : Int) * 3286503496279348222024953966756751731466250254291556024369098801351522398071494660900442969576578334128360696364314682131363160335089279339273005371014069314141 * (3363616518553158465617920 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))) = N3.frac (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411) (3180567083943241525770237222384351040555879117685554930843240266982774454735857497723885660479534728355690218717120563876326347443243052695391988687505478123520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3180567083943241525770237222384351040555879117685554930843240266982774454735857497723885660479534728355690218717120563876326347443243052695391988687505478123520 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411 : Int) * (1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760 : Int) = (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411 : Int) * 1 * 3180567083943241525770237222384351040555879117685554930843240266982774454735857497723885660479534728355690218717120563876326347443243052695391988687505478123520 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2)))) = N3.frac (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411) (1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G007082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G007082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G007082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((382398925303 : Int) * 1099511627776 - (764797850605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G007082P05LogUp - q11EdgeS005G007082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (764797850605 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (764797850605 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (764797850605 : Int) = (1 : Int) * 1099511627776 * (764797850605 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P05LogUp - q11EdgeS005G007082P05LogDown) / q11EdgeS005G007082P05LogDown) = N3.frac (1) (764797850605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3498623792337565678347260944622786144611467029454110423927564293681051900209443247496274226527488201191259240588832620263958982187567357964931187556256025935872 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-18879007689884216341243821061263067121286882295760610311666875755132524134558652086007115934591393416875000602917877166830716074392587192 : Int) * 1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760 - (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411 : Int) * 52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955) * (3498623792337565678347260944622786144611467029454110423927564293681051900209443247496274226527488201191259240588832620263958982187567357964931187556256025935872 : Int) = (-1270034843847793302019156482835894406432357550682099548164201603522946795539948639480583779927041815615229543900583974444346531473814711568575811604090262477517 : Int) * 52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 * 1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) = N3.frac (-1270034843847793302019156482835894406432357550682099548164201603522946795539948639480583779927041815615229543900583974444346531473814711568575811604090262477517) (3498623792337565678347260944622786144611467029454110423927564293681051900209443247496274226527488201191259240588832620263958982187567357964931187556256025935872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G007082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3498623792337565678347260944622786144611467029454110423927564293681051900209443247496274226527488201191259240588832620263958982187567357964931187556256025935872 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1270034843847793302019156482835894406432357550682099548164201603522946795539948639480583779927041815615229543900583974444346531473814711568575811604090262477517 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3498623792337565678347260944622786144611467029454110423927564293681051900209443247496274226527488201191259240588832620263958982187567357964931187556256025935872) * (1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 : Int) = (550759493661372155154309591831322908525180199880639288255581772250829304382451067478329308997044756818476280991727494836331281420561413840904510369673865561123169983717262287 : Int) * 3498623792337565678347260944622786144611467029454110423927564293681051900209443247496274226527488201191259240588832620263958982187567357964931187556256025935872 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) + ((q11EdgeS005G007082P05LogK : Rat) * L2.lo)) = N3.frac (550759493661372155154309591831322908525180199880639288255581772250829304382451067478329308997044756818476280991727494836331281420561413840904510369673865561123169983717262287) (1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-18879007689884216341243821061263067121286882295760610311666875755132524134558652086007115934591393416875000602917877166830716074392587192 : Int) * 1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760 + (661845550744902885308276132714093452247128473810745847791533103737475239902373549269347688878937568752747943962099640444346090956113524627367866965411 : Int) * 52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955) * (17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360 : Int) = (-6350174204678364393707918937397397112451731803973671316984599366201005695475287919550700815709559922739521206942465105055540567593459556808381516218358239148543 : Int) * 52006876720930123517972632773912434404664678237066514333163706248742806337787810232173315730633560117800804895714520668592027177388629955 * 1590283541971620762885118611192175520277939558842777465421620133491387227367928748861942830239767364177845109358560281938163173721621526347695994343752739061760 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) = N3.frac (-6350174204678364393707918937397397112451731803973671316984599366201005695475287919550700815709559922739521206942465105055540567593459556808381516218358239148543) (17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (764797850605 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6350174204678364393707918937397397112451731803973671316984599366201005695475287919550700815709559922739521206942465105055540567593459556808381516218358239148543 : Int) * 764797850605 + (1 : Int) * 17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360) * (17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360 : Int) = (-6350174204655491527436328680838197580830665905197527442642244052123549990740311797250688253898652934393465169969306258133856542574690270552435034929247613696511 : Int) * 17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360 * 764797850605 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) + ((q11EdgeS005G007082P05LogUp - q11EdgeS005G007082P05LogDown) / q11EdgeS005G007082P05LogDown)) = N3.frac (-6350174204655491527436328680838197580830665905197527442642244052123549990740311797250688253898652934393465169969306258133856542574690270552435034929247613696511) (17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G007082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6350174204655491527436328680838197580830665905197527442642244052123549990740311797250688253898652934393465169969306258133856542574690270552435034929247613696511 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360) * (1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 : Int) = (550759495052160708647518176836411932088837784351014752590243380054026644306220944112987731966634310643870331653410678038486624571399068945709867158513352205953745539307060273 : Int) * 17493118961687828391736304723113930723057335147270552119637821468405259501047216237481371132637441005956296202944163101319794910937836789824655937781280129679360 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) + ((q11EdgeS005G007082P05LogUp - q11EdgeS005G007082P05LogDown) / q11EdgeS005G007082P05LogDown)) + ((q11EdgeS005G007082P05LogK : Rat) * L2.hi)) = N3.frac (550759495052160708647518176836411932088837784351014752590243380054026644306220944112987731966634310643870331653410678038486624571399068945709867158513352205953745539307060273) (1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (362989850751 : Int) * 1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 ≤ (550759493661372155154309591831322908525180199880639288255581772250829304382451067478329308997044756818476280991727494836331281420561413840904510369673865561123169983717262287 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (550759493661372155154309591831322908525180199880639288255581772250829304382451067478329308997044756818476280991727494836331281420561413840904510369673865561123169983717262287 : Int) * 1099511627776 < ((362989850751 : Int)+1) * 1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) + ((q11EdgeS005G007082P05LogK : Rat) * L2.lo))) = N3.frac (362989850751) 1099511627776 := root129_rdn_cert (362989850751 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((362989851669 : Int)-1) * 1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 < (550759495052160708647518176836411932088837784351014752590243380054026644306220944112987731966634310643870331653410678038486624571399068945709867158513352205953745539307060273 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (550759495052160708647518176836411932088837784351014752590243380054026644306220944112987731966634310643870331653410678038486624571399068945709867158513352205953745539307060273 : Int) * 1099511627776 ≤ (362989851669 : Int) * 1668273826760084952520018074332612106614812388159804546321661135521436643700334190128457177413696384997968311590591726428966036886008910162416070726516736000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) + ((q11EdgeS005G007082P05LogUp - q11EdgeS005G007082P05LogDown) / q11EdgeS005G007082P05LogDown)) + ((q11EdgeS005G007082P05LogK : Rat) * L2.hi))) = N3.frac (362989851669) 1099511627776 := root129_rup_cert (362989851669 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G007082P05LogPositive.lo = N3.frac (362989850751) (1099511627776) := by simp only [q11EdgeS005G007082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G007082P05LogPositive.hi = N3.frac (362989851669) (1099511627776) := by simp only [q11EdgeS005G007082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (362989850751 : Int) * 1099511627776 = (362989850751 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) + ((q11EdgeS005G007082P05LogK : Rat) * L2.lo))) = q11EdgeS005G007082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (362989851669 : Int) * 1099511627776 = (362989851669 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G007082P05LogY * q11EdgeS005G007082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P05LogY) * q11EdgeS005G007082P05LogP6) / ((1 : Rat) - (q11EdgeS005G007082P05LogY ^ 2))))) + ((q11EdgeS005G007082P05LogUp - q11EdgeS005G007082P05LogDown) / q11EdgeS005G007082P05LogDown)) + ((q11EdgeS005G007082P05LogK : Rat) * L2.hi))) = q11EdgeS005G007082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G007082P05LogValue : QI := ⟨((362989850751 : Rat) / 1099511627776), ((362989851669 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P05LogValue_exact : logI q11EdgeS005G007082P05LogArgument = q11EdgeS005G007082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P05LogArgument q11EdgeS005G007082P05LogK q11EdgeS005G007082P05LogPositive q11EdgeS005G007082P05LogValue q11EdgeS005G007082P05LogK_exact q11EdgeS005G007082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P05LogArgument = N3.frac (5301245785270509940818999468957864089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3810667994158391243771853190506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3810667994158391243771853190506250000 < (5301245785270509940818999468957864089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P05LogPositive.lo = N3.frac (362989850751) (1099511627776) := by simp only [q11EdgeS005G007082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P05LogPositive.hi = N3.frac (362989851669) (1099511627776) := by simp only [q11EdgeS005G007082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P05LogValue.lo = N3.frac (362989850751) (1099511627776) := by simp only [q11EdgeS005G007082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P05LogValue.hi = N3.frac (362989851669) (1099511627776) := by simp only [q11EdgeS005G007082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (362989850751 : Int) * 1099511627776 = (362989850751 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P05LogPositive.lo = q11EdgeS005G007082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (362989851669 : Int) * 1099511627776 = (362989851669 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P05LogPositive.hi = q11EdgeS005G007082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P05AtanMagnitude : Rat := ((555314016521630533 : Rat) / 2234473568500000000)
def q11EdgeS005G007082P05AtanReduced : Rat := ((555314016521630533 : Rat) / 2234473568500000000)
def q11EdgeS005G007082P05AtanRatio : Rat := ((-13217502413477868 : Rat) / 9493208290521630533)
def q11EdgeS005G007082P05AtanDown : Rat := ((-95678913 : Rat) / 68719476736)
def q11EdgeS005G007082P05AtanUp : Rat := ((-1530862607 : Rat) / 1099511627776)
def q11EdgeS005G007082P05AtanIndex : Nat := 1
theorem q11EdgeS005G007082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P05AtanArgument = q11EdgeS005G007082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P05AtanArgument = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2234473568500000000 ≤ (555314016521630533 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P05AtanMagnitude = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (555314016521630533 : Int) * 2234473568500000000 = (555314016521630533 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P05AtanArgument = q11EdgeS005G007082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P05AtanMagnitude = q11EdgeS005G007082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P05AtanMagnitude = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (555314016521630533 : Int) * 1 ≤ (1 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P05AtanReduced = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (555314016521630533 : Int) * 2234473568500000000 = (555314016521630533 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P05AtanMagnitude = q11EdgeS005G007082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P05AtanIndex_exact : atIdx q11EdgeS005G007082P05AtanReduced = q11EdgeS005G007082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P05AtanReduced = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2234473568500000000 ≤ (555314016521630533 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (555314016521630533 : Int) * 8 < (3 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G007082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G007082P05AtanIndex]
theorem q11EdgeS005G007082P05AtanRatio_exact : (q11EdgeS005G007082P05AtanReduced - (q11EdgeS005G007082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P05AtanReduced * ((q11EdgeS005G007082P05AtanIndex : Rat) / 4)) = q11EdgeS005G007082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P05AtanReduced = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G007082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G007082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((555314016521630533 : Int) * 4 - (1 : Int) * 2234473568500000000) * (2234473568500000000 : Int) = (-3304375603369467 : Int) * 2234473568500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P05AtanReduced - ((q11EdgeS005G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3304375603369467) (2234473568500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (555314016521630533 : Int) * (1 : Int) * (8937894274000000000 : Int) = (555314016521630533 : Int) * 2234473568500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P05AtanReduced * ((q11EdgeS005G007082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (555314016521630533) (8937894274000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8937894274000000000 + (555314016521630533 : Int) * 1) * (8937894274000000000 : Int) = (9493208290521630533 : Int) * 1 * 8937894274000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P05AtanReduced * ((q11EdgeS005G007082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9493208290521630533) (8937894274000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9493208290521630533 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9493208290521630533 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-3304375603369467 : Int) * 8937894274000000000 * (9493208290521630533 : Int) = (-13217502413477868 : Int) * 2234473568500000000 * (9493208290521630533 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P05AtanReduced - ((q11EdgeS005G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P05AtanReduced * ((q11EdgeS005G007082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-13217502413477868) (9493208290521630533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P05AtanRatio = N3.frac (-13217502413477868) (9493208290521630533) := by simp only [q11EdgeS005G007082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (9493208290521630533 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (9493208290521630533 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-13217502413477868 : Int) * 9493208290521630533 = (-13217502413477868 : Int) * 9493208290521630533 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P05AtanReduced - ((q11EdgeS005G007082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P05AtanReduced * ((q11EdgeS005G007082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P05AtanDown_exact : rdn q11EdgeS005G007082P05AtanRatio = q11EdgeS005G007082P05AtanDown := by
  have hBridge1 : q11EdgeS005G007082P05AtanRatio = N3.frac (-13217502413477868) (9493208290521630533) := by simp only [q11EdgeS005G007082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9493208290521630533 : Nat) := by decide +kernel
  have hInt3 : (-1530862608 : Int) * 9493208290521630533 ≤ (-13217502413477868 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-13217502413477868 : Int) * 1099511627776 < ((-1530862608 : Int)+1) * 9493208290521630533 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P05AtanRatio) = N3.frac (-1530862608) 1099511627776 := root129_rdn_cert (-1530862608 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1530862608 : Int) * 68719476736 = (-95678913 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P05AtanRatio) = q11EdgeS005G007082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P05AtanUp_exact : rup q11EdgeS005G007082P05AtanRatio = q11EdgeS005G007082P05AtanUp := by
  have hBridge1 : q11EdgeS005G007082P05AtanRatio = N3.frac (-13217502413477868) (9493208290521630533) := by simp only [q11EdgeS005G007082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9493208290521630533 : Nat) := by decide +kernel
  have hInt3 : ((-1530862607 : Int)-1) * 9493208290521630533 < (-13217502413477868 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-13217502413477868 : Int) * 1099511627776 ≤ (-1530862607 : Int) * 9493208290521630533 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P05AtanRatio) = N3.frac (-1530862607) 1099511627776 := root129_rup_cert (-1530862607 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P05AtanUp = N3.frac (-1530862607) (1099511627776) := by simp only [q11EdgeS005G007082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1530862607 : Int) * 1099511627776 = (-1530862607 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P05AtanRatio) = q11EdgeS005G007082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P05AtanH0 : Rat := ((82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407 : Rat) / (35 * 2 ^ 360))
def q11EdgeS005G007082P05AtanH1 : Rat := ((17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011 : Rat) / (105 * 2 ^ 288))
def q11EdgeS005G007082P05AtanH2 : Rat := ((737185020925665111440440886840087907720494439347161740932297022007 : Rat) / (35 * 2 ^ 216))
def q11EdgeS005G007082P05AtanH3 : Rat := ((22300711574715046686823173914042129089864821 : Rat) / (7 * 2 ^ 144))
def q11EdgeS005G007082P05AtanH4 : Rat := ((4722358992861505599685 : Rat) / (9 * 2 ^ 72))
def q11EdgeS005G007082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P05AtanP1 : Rat := ((9154454392861569 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G007082P05AtanP2 : Rat := ((83804035230982477896864397141761 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G007082P05AtanP3 : Rat := ((767180218459793238087915545941949794845341883009 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G007082P05AtanP4 : Rat := ((7023116320995752377464005752019527385467098704448396586330181121 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G007082P05AtanP5 : Rat := ((64292798056317346470783798658587711315415270896404636830781034323781841250238849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G007082P05AtanP6 : Rat := ((588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G007082P05AtanH6_exact : hsum (-q11EdgeS005G007082P05AtanDown ^ 2) 6 0 = q11EdgeS005G007082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge8 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (-9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P05AtanH5_exact : hsum (-q11EdgeS005G007082P05AtanDown ^ 2) 5 1 = q11EdgeS005G007082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge8 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (-9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9154454392861569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH6)) = q11EdgeS005G007082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P05AtanDown ^ 2) 5 0 q11EdgeS005G007082P05AtanH6 q11EdgeS005G007082P05AtanH5 q11EdgeS005G007082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d42183053ee4b243 : q11EdgeS005G007082P05AtanH4 = N3.frac (4722358992861505599685) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanH4_exact : hsum (-q11EdgeS005G007082P05AtanDown ^ 2) 4 2 = q11EdgeS005G007082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge8 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (-9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P05AtanH4 = N3.frac (4722358992861505599685) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d42183053ee4b243
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9154454392861569 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-832223126623779 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH5) = N3.frac (-832223126623779) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-832223126623779 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4722358992861505599685 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH5)) = N3.frac (4722358992861505599685) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4722358992861505599685 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4722358992861505599685 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH5)) = q11EdgeS005G007082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P05AtanDown ^ 2) 4 1 q11EdgeS005G007082P05AtanH5 q11EdgeS005G007082P05AtanH4 q11EdgeS005G007082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_32448b377110bf73 : q11EdgeS005G007082P05AtanH3 = N3.frac (22300711574715046686823173914042129089864821) (((7 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanH3_exact : hsum (-q11EdgeS005G007082P05AtanDown ^ 2) 3 3 = q11EdgeS005G007082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge8 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (-9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P05AtanH3 = N3.frac (22300711574715046686823173914042129089864821) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_32448b377110bf73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P05AtanH4 = N3.frac (4722358992861505599685) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d42183053ee4b243
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-9154454392861569 : Int) * (4722358992861505599685 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (-4803402225207816077765515176059445085 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH4) = N3.frac (-4803402225207816077765515176059445085) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 144 : Nat) : Int) + (-4803402225207816077765515176059445085 : Int) * 7) * (((7 * 2 ^ 144 : Nat) : Int) : Int) = (22300711574715046686823173914042129089864821 : Int) * 7 * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH4)) = N3.frac (22300711574715046686823173914042129089864821) (((7 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (22300711574715046686823173914042129089864821 : Int) * ((7 * 2 ^ 144 : Nat) : Int) = (22300711574715046686823173914042129089864821 : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH4)) = q11EdgeS005G007082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P05AtanDown ^ 2) 3 2 q11EdgeS005G007082P05AtanH4 q11EdgeS005G007082P05AtanH3 q11EdgeS005G007082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0213a4f12e874b50 : q11EdgeS005G007082P05AtanH2 = N3.frac (737185020925665111440440886840087907720494439347161740932297022007) (((35 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanH2_exact : hsum (-q11EdgeS005G007082P05AtanDown ^ 2) 2 4 = q11EdgeS005G007082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge8 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (-9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P05AtanH2 = N3.frac (737185020925665111440440886840087907720494439347161740932297022007) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0213a4f12e874b50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P05AtanH3 = N3.frac (22300711574715046686823173914042129089864821) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_32448b377110bf73
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-9154454392861569 : Int) * (22300711574715046686823173914042129089864821 : Int) * (((7 * 2 ^ 216 : Nat) : Int) : Int) = (-204150847039088997061389121023702354245691336407569575964149 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH3) = N3.frac (-204150847039088997061389121023702354245691336407569575964149) (((7 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 216 : Nat) : Int) + (-204150847039088997061389121023702354245691336407569575964149 : Int) * 5) * (((35 * 2 ^ 216 : Nat) : Int) : Int) = (737185020925665111440440886840087907720494439347161740932297022007 : Int) * 5 * ((7 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH3)) = N3.frac (737185020925665111440440886840087907720494439347161740932297022007) (((35 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (737185020925665111440440886840087907720494439347161740932297022007 : Int) * ((35 * 2 ^ 216 : Nat) : Int) = (737185020925665111440440886840087907720494439347161740932297022007 : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH3)) = q11EdgeS005G007082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P05AtanDown ^ 2) 2 3 q11EdgeS005G007082P05AtanH3 q11EdgeS005G007082P05AtanH2 q11EdgeS005G007082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef4c7ea105183f18 : q11EdgeS005G007082P05AtanH1 = N3.frac (17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011) (((105 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanH1_exact : hsum (-q11EdgeS005G007082P05AtanDown ^ 2) 1 5 = q11EdgeS005G007082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge8 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (-9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P05AtanH1 = N3.frac (17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ef4c7ea105183f18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P05AtanH2 = N3.frac (737185020925665111440440886840087907720494439347161740932297022007) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0213a4f12e874b50
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-9154454392861569 : Int) * (737185020925665111440440886840087907720494439347161740932297022007 : Int) * (((35 * 2 ^ 288 : Nat) : Int) : Int) = (-6748526653164702646241017887348246962931898727260041085625927441733800017697548983 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH2) = N3.frac (-6748526653164702646241017887348246962931898727260041085625927441733800017697548983) (((35 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 288 : Nat) : Int) + (-6748526653164702646241017887348246962931898727260041085625927441733800017697548983 : Int) * 3) * (((105 * 2 ^ 288 : Nat) : Int) : Int) = (17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011 : Int) * 3 * ((35 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH2)) = N3.frac (17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011) (((105 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011 : Int) * ((105 * 2 ^ 288 : Nat) : Int) = (17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011 : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH2)) = q11EdgeS005G007082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P05AtanDown ^ 2) 1 4 q11EdgeS005G007082P05AtanH2 q11EdgeS005G007082P05AtanH1 q11EdgeS005G007082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cb53e2cf0ee32f5b : q11EdgeS005G007082P05AtanH0 = N3.frac (82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407) (((35 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanH0_exact : hsum (-q11EdgeS005G007082P05AtanDown ^ 2) 0 6 = q11EdgeS005G007082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge8 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (-9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P05AtanH0 = N3.frac (82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_cb53e2cf0ee32f5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P05AtanH1 = N3.frac (17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ef4c7ea105183f18
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-9154454392861569 : Int) * (17406293028762572981330439962085067358775076482210988330292982313478257194038615051010011 : Int) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (-53115038560197080344219640451717948062616002680648258620204459197047182281771181447908851588600652055753 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH1) = N3.frac (-53115038560197080344219640451717948062616002680648258620204459197047182281771181447908851588600652055753) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 360 : Nat) : Int) + (-53115038560197080344219640451717948062616002680648258620204459197047182281771181447908851588600652055753 : Int) * 1) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407 : Int) * 1 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH1)) = N3.frac (82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407 : Int) * ((35 * 2 ^ 360 : Nat) : Int) = (82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407 : Int) * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P05AtanDown ^ 2)) * q11EdgeS005G007082P05AtanH1)) = q11EdgeS005G007082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P05AtanDown ^ 2) 0 5 q11EdgeS005G007082P05AtanH1 q11EdgeS005G007082P05AtanH0 q11EdgeS005G007082P05AtanH1_exact hBridge33
theorem q11EdgeS005G007082P05AtanP0_exact : (q11EdgeS005G007082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_446ab6ac5d573597 : q11EdgeS005G007082P05AtanP1 = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanP1_exact : (q11EdgeS005G007082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P05AtanP1 = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_446ab6ac5d573597
  have hBridge2 : q11EdgeS005G007082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge10 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9154454392861569 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P05AtanP0 * (q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9154454392861569 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (9154454392861569 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P05AtanP0 * (q11EdgeS005G007082P05AtanDown ^ 2)) = q11EdgeS005G007082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05AtanDown ^ 2) 0 q11EdgeS005G007082P05AtanP0 q11EdgeS005G007082P05AtanP1 q11EdgeS005G007082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a3d28cdc54e4e631 : q11EdgeS005G007082P05AtanP2 = N3.frac (83804035230982477896864397141761) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanP2_exact : (q11EdgeS005G007082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P05AtanP2 = N3.frac (83804035230982477896864397141761) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a3d28cdc54e4e631
  have hBridge2 : q11EdgeS005G007082P05AtanP1 = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_446ab6ac5d573597
  have hBridge3 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge10 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9154454392861569 : Int) * (9154454392861569 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (83804035230982477896864397141761 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P05AtanP1 * (q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (83804035230982477896864397141761) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83804035230982477896864397141761 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (83804035230982477896864397141761 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P05AtanP1 * (q11EdgeS005G007082P05AtanDown ^ 2)) = q11EdgeS005G007082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05AtanDown ^ 2) 1 q11EdgeS005G007082P05AtanP1 q11EdgeS005G007082P05AtanP2 q11EdgeS005G007082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_88e3423beb298358 : q11EdgeS005G007082P05AtanP3 = N3.frac (767180218459793238087915545941949794845341883009) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanP3_exact : (q11EdgeS005G007082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P05AtanP3 = N3.frac (767180218459793238087915545941949794845341883009) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_88e3423beb298358
  have hBridge2 : q11EdgeS005G007082P05AtanP2 = N3.frac (83804035230982477896864397141761) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_a3d28cdc54e4e631
  have hBridge3 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge10 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83804035230982477896864397141761 : Int) * (9154454392861569 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (767180218459793238087915545941949794845341883009 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P05AtanP2 * (q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (767180218459793238087915545941949794845341883009) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (767180218459793238087915545941949794845341883009 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (767180218459793238087915545941949794845341883009 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P05AtanP2 * (q11EdgeS005G007082P05AtanDown ^ 2)) = q11EdgeS005G007082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05AtanDown ^ 2) 2 q11EdgeS005G007082P05AtanP2 q11EdgeS005G007082P05AtanP3 q11EdgeS005G007082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e7b8927625774f04 : q11EdgeS005G007082P05AtanP4 = N3.frac (7023116320995752377464005752019527385467098704448396586330181121) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanP4_exact : (q11EdgeS005G007082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P05AtanP4 = N3.frac (7023116320995752377464005752019527385467098704448396586330181121) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e7b8927625774f04
  have hBridge2 : q11EdgeS005G007082P05AtanP3 = N3.frac (767180218459793238087915545941949794845341883009) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_88e3423beb298358
  have hBridge3 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge10 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (767180218459793238087915545941949794845341883009 : Int) * (9154454392861569 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (7023116320995752377464005752019527385467098704448396586330181121 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P05AtanP3 * (q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (7023116320995752377464005752019527385467098704448396586330181121) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7023116320995752377464005752019527385467098704448396586330181121 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (7023116320995752377464005752019527385467098704448396586330181121 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P05AtanP3 * (q11EdgeS005G007082P05AtanDown ^ 2)) = q11EdgeS005G007082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05AtanDown ^ 2) 3 q11EdgeS005G007082P05AtanP3 q11EdgeS005G007082P05AtanP4 q11EdgeS005G007082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1ade0a890571ba2 : q11EdgeS005G007082P05AtanP5 = N3.frac (64292798056317346470783798658587711315415270896404636830781034323781841250238849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanP5_exact : (q11EdgeS005G007082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P05AtanP5 = N3.frac (64292798056317346470783798658587711315415270896404636830781034323781841250238849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f1ade0a890571ba2
  have hBridge2 : q11EdgeS005G007082P05AtanP4 = N3.frac (7023116320995752377464005752019527385467098704448396586330181121) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e7b8927625774f04
  have hBridge3 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge10 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7023116320995752377464005752019527385467098704448396586330181121 : Int) * (9154454392861569 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (64292798056317346470783798658587711315415270896404636830781034323781841250238849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P05AtanP4 * (q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (64292798056317346470783798658587711315415270896404636830781034323781841250238849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64292798056317346470783798658587711315415270896404636830781034323781841250238849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (64292798056317346470783798658587711315415270896404636830781034323781841250238849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P05AtanP4 * (q11EdgeS005G007082P05AtanDown ^ 2)) = q11EdgeS005G007082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05AtanDown ^ 2) 4 q11EdgeS005G007082P05AtanP4 q11EdgeS005G007082P05AtanP5 q11EdgeS005G007082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d1e6ce8c877dc79a : q11EdgeS005G007082P05AtanP6 = N3.frac (588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanP6_exact : (q11EdgeS005G007082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P05AtanP6 = N3.frac (588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d1e6ce8c877dc79a
  have hBridge2 : q11EdgeS005G007082P05AtanP5 = N3.frac (64292798056317346470783798658587711315415270896404636830781034323781841250238849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f1ade0a890571ba2
  have hBridge3 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95678913 : Int) * (-95678913 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (9154454392861569 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P05AtanDown ^ 2) = (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanDown) := pow_two q11EdgeS005G007082P05AtanDown
  have hBridge10 : (q11EdgeS005G007082P05AtanDown ^ 2) = N3.frac (9154454392861569) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64292798056317346470783798658587711315415270896404636830781034323781841250238849 : Int) * (9154454392861569 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P05AtanP5 * (q11EdgeS005G007082P05AtanDown ^ 2)) = N3.frac (588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P05AtanP5 * (q11EdgeS005G007082P05AtanDown ^ 2)) = q11EdgeS005G007082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P05AtanDown ^ 2) 5 q11EdgeS005G007082P05AtanP5 q11EdgeS005G007082P05AtanP6 q11EdgeS005G007082P05AtanP5_exact hBridge19
def q11EdgeS005G007082P05AtanSeries : QI := ⟨((-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723 : Rat) / (455 * 2 ^ 468)), ((-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533 : Rat) / (455 * 2 ^ 468))⟩
def q11EdgeS005G007082P05AtanShifted : QI := ⟨((8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Rat) / (43392181396484375 * 2 ^ 468)), ((8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Rat) / (43392181396484375 * 2 ^ 468))⟩
def q11EdgeS005G007082P05AtanPositive : QI := ⟨((8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Rat) / (43392181396484375 * 2 ^ 468)), ((8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Rat) / (43392181396484375 * 2 ^ 468))⟩
def q11EdgeS005G007082P05AtanValue : QI := ⟨((133913013523 : Rat) / 549755813888), ((33478253381 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_6bb270129b3eee86 : q11EdgeS005G007082P05AtanSeries.lo = N3.frac (-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45864a826f06c295 : q11EdgeS005G007082P05AtanSeries.hi = N3.frac (-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanSeries_exact : atser q11EdgeS005G007082P05AtanRatio = q11EdgeS005G007082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P05AtanRatio q11EdgeS005G007082P05AtanDown q11EdgeS005G007082P05AtanUp q11EdgeS005G007082P05AtanH0 q11EdgeS005G007082P05AtanP6 q11EdgeS005G007082P05AtanSeries
    q11EdgeS005G007082P05AtanDown_exact q11EdgeS005G007082P05AtanUp_exact q11EdgeS005G007082P05AtanH0_exact q11EdgeS005G007082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P05AtanDown = N3.frac (-95678913) (68719476736) := by simp only [q11EdgeS005G007082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P05AtanUp = N3.frac (-1530862607) (1099511627776) := by simp only [q11EdgeS005G007082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P05AtanH0 = N3.frac (82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_cb53e2cf0ee32f5b
  have hBridge7 : q11EdgeS005G007082P05AtanP6 = N3.frac (588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d1e6ce8c877dc79a
  have hInt8 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-95678913 : Int) * 1 < (0 : Int) * 68719476736 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-95678913 : Int) * (82198937282045602779051476667986344240200826595788514826496563799168118831829013750048017034615316005465668407 : Int) * (((35 * 2 ^ 396 : Nat) : Int) : Int) = (-7864704968901297690329424458637795315746225990386535476483574822539555914084229837466647967677476808554457212000201591 : Int) * 68719476736 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanH0) = N3.frac (-7864704968901297690329424458637795315746225990386535476483574822539555914084229837466647967677476808554457212000201591) (((35 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082P05AtanDown) = N3.frac (95678913) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-95678913) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (95678913 : Int) * (588565487596016077473835725194038708995112179811772224175652847005306611644402199461201842894081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (56313306082501801423220388127132337756575655677450911012718785466823041833849544979256978001702444213953 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082P05AtanDown) * q11EdgeS005G007082P05AtanP6) = N3.frac (56313306082501801423220388127132337756575655677450911012718785466823041833849544979256978001702444213953) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (56313306082501801423220388127132337756575655677450911012718785466823041833849544979256978001702444213953 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (56313306082501801423220388127132337756575655677450911012718785466823041833849544979256978001702444213953 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082P05AtanDown) * q11EdgeS005G007082P05AtanP6) / (13 : Rat)) = N3.frac (56313306082501801423220388127132337756575655677450911012718785466823041833849544979256978001702444213953) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-7864704968901297690329424458637795315746225990386535476483574822539555914084229837466647967677476808554457212000201591 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (56313306082501801423220388127132337756575655677450911012718785466823041833849544979256978001702444213953 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanH0) - (((-q11EdgeS005G007082P05AtanDown) * q11EdgeS005G007082P05AtanP6) / (13 : Rat))) = N3.frac (-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-7864704968901297690329424458637795315746225990386535476483574822539555914084229837466647967677476808554457212000201591 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (56313306082501801423220388127132337756575655677450911012718785466823041833849544979256978001702444213953 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-482820248856371966961874071658784724093563694832936780281033246621006206021081580453413963326652886381450115200512413242346565093018016986013 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanH0) + (((-q11EdgeS005G007082P05AtanDown) * q11EdgeS005G007082P05AtanP6) / (13 : Rat))) = N3.frac (-482820248856371966961874071658784724093563694832936780281033246621006206021081580453413963326652886381450115200512413242346565093018016986013) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-1530862607 : Int) * 68719476736 - (-95678913 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082P05AtanUp - q11EdgeS005G007082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-482820248856371966961874071658784724093563694832936780281033246621006206021081580453413963326652886381450115200512413242346565093018016986013 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 468 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533 : Int) * ((455 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanH0) + (((-q11EdgeS005G007082P05AtanDown) * q11EdgeS005G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P05AtanUp - q11EdgeS005G007082P05AtanDown)) = N3.frac (-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082P05AtanSeries.lo = N3.frac (-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6bb270129b3eee86
  have hBridge53 : q11EdgeS005G007082P05AtanSeries.hi = N3.frac (-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_45864a826f06c295
  have hInt54 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanH0) - (((-q11EdgeS005G007082P05AtanDown) * q11EdgeS005G007082P05AtanP6) / (13 : Rat))) = q11EdgeS005G007082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082P05AtanDown * q11EdgeS005G007082P05AtanH0) + (((-q11EdgeS005G007082P05AtanDown) * q11EdgeS005G007082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P05AtanUp - q11EdgeS005G007082P05AtanDown)) = q11EdgeS005G007082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f750d3482c62ec30 : q11EdgeS005G007082P05AtanShifted.lo = N3.frac (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23b5ed8ca601c65d : q11EdgeS005G007082P05AtanShifted.hi = N3.frac (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanShifted_exact : atanS q11EdgeS005G007082P05AtanReduced = q11EdgeS005G007082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P05AtanReduced q11EdgeS005G007082P05AtanRatio q11EdgeS005G007082P05AtanIndex q11EdgeS005G007082P05AtanSeries q11EdgeS005G007082P05AtanShifted
    q11EdgeS005G007082P05AtanIndex_exact q11EdgeS005G007082P05AtanRatio_exact q11EdgeS005G007082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P05AtanSeries.lo = N3.frac (-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6bb270129b3eee86
  have hBridge9 : q11EdgeS005G007082P05AtanSeries.hi = N3.frac (-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_45864a826f06c295
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (-482820248856371966961874071658784728035495120608062879906460415520269848981377477874977734216967869059063043569980561790335025212189111962723 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Int) * 1000000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G007082P05AtanSeries.lo) = N3.frac (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (-482820248540980789255631381381740110647287923567042062957034111195364153726168406690524048705855797687104238191934162995486908797472206533533 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) = (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Int) * 1000000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G007082P05AtanSeries.hi) = N3.frac (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082P05AtanShifted.lo = N3.frac (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f750d3482c62ec30
  have hBridge21 : q11EdgeS005G007082P05AtanShifted.hi = N3.frac (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_23b5ed8ca601c65d
  have hInt22 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G007082P05AtanSeries.lo) = q11EdgeS005G007082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G007082P05AtanSeries.hi) = q11EdgeS005G007082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4a67831842fa9e44 : q11EdgeS005G007082P05AtanPositive.lo = N3.frac (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73ad3d58b6218d41 : q11EdgeS005G007082P05AtanPositive.hi = N3.frac (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P05AtanPositive_exact : atanP q11EdgeS005G007082P05AtanMagnitude = q11EdgeS005G007082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P05AtanMagnitude q11EdgeS005G007082P05AtanReduced q11EdgeS005G007082P05AtanShifted q11EdgeS005G007082P05AtanPositive
    q11EdgeS005G007082P05AtanReduced_exact q11EdgeS005G007082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P05AtanMagnitude = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (555314016521630533 : Int) * 1 ≤ (1 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P05AtanShifted.lo = N3.frac (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f750d3482c62ec30
  have hBridge10 : q11EdgeS005G007082P05AtanShifted.hi = N3.frac (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_23b5ed8ca601c65d
  have hBridge11 : q11EdgeS005G007082P05AtanPositive.lo = N3.frac (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a67831842fa9e44
  have hBridge12 : q11EdgeS005G007082P05AtanPositive.hi = N3.frac (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73ad3d58b6218d41
  have hInt13 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt15 : (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P05AtanShifted.lo = q11EdgeS005G007082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : (((43392181396484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt19 : (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) = (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P05AtanShifted.hi = q11EdgeS005G007082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P05AtanValue_exact : atanI q11EdgeS005G007082P05AtanArgument = q11EdgeS005G007082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P05AtanArgument q11EdgeS005G007082P05AtanMagnitude q11EdgeS005G007082P05AtanPositive q11EdgeS005G007082P05AtanValue
    q11EdgeS005G007082P05AtanMagnitude_exact q11EdgeS005G007082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P05AtanArgument = N3.frac (555314016521630533) (2234473568500000000) := by simp only [q11EdgeS005G007082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2234473568500000000 ≤ (555314016521630533 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P05AtanPositive.lo = N3.frac (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a67831842fa9e44
  have hBridge10 : q11EdgeS005G007082P05AtanPositive.hi = N3.frac (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427) (((43392181396484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73ad3d58b6218d41
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (267826027046 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) ≤ (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7073091161437187589645102618559876961031338457046338929684301127417376319395177073660214525488647884246899217216070213056974014757807889527302243635750240256 rfl
  have hInt13 : (8055683716820659757896631132237376535114480061002004041015500684635622146232564190841627400619669004142751613092453785273348249387196455253616640127372467981 : Int) * 1099511627776 < ((267826027046 : Int)+1) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25998070794012925930349130640344329352059343454226632813123502935301711289764428437681478281987594348767795515869040882918850359344158958472697756364249759743 rfl
  have hBridge14 : (rdn q11EdgeS005G007082P05AtanPositive.lo) = N3.frac (267826027046) 1099511627776 := root129_rdn_cert (267826027046 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((267826027048 : Int)-1) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) < (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7073091234161441817806458054167034697650803219848873166778896425905819944299202363713766739427364259008351510540953156253257710360030426952002138131086180351 rfl
  have hInt17 : (8055683716850737804542729767400588909045891485611645646176074052883684761400080688476691362191205537645823526136800648286554773978976733886798109127041245427 : Int) * 1099511627776 ≤ (267826027048 : Int) * ((43392181396484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25998070721288671702187775204737171615439878691424098576028907636813267664860403147627926068048877974006343222544157939722566663741936421047997861868913819648 rfl
  have hBridge18 : (rup q11EdgeS005G007082P05AtanPositive.hi) = N3.frac (267826027048) 1099511627776 := root129_rup_cert (267826027048 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082P05AtanValue.lo = N3.frac (133913013523) (549755813888) := by simp only [q11EdgeS005G007082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082P05AtanValue.hi = N3.frac (33478253381) (137438953472) := by simp only [q11EdgeS005G007082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (267826027046 : Int) * 549755813888 = (133913013523 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082P05AtanPositive.lo) = q11EdgeS005G007082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (267826027048 : Int) * 137438953472 = (33478253381 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082P05AtanPositive.hi) = q11EdgeS005G007082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082P05 : EV := ⟨⟨((45419263077 : Rat) / 1099511627776), ((45419263211 : Rat) / 1099511627776)⟩, ⟨((362989850751 : Rat) / 2199023255552), ((362989851669 : Rat) / 2199023255552)⟩, ⟨((133913013523 : Rat) / 549755813888), ((33478253381 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G007082P05AtU_exact : edge q11EdgeS005G007082P05U q11EdgeS005G007082Y = q11EdgeS005G007082P05 := by
  refine q11Edge082_exact q11EdgeS005G007082P05U q11EdgeS005G007082Y q11EdgeS005G007082P05LogArgument q11EdgeS005G007082P05AtanArgument q11EdgeS005G007082P05LogValue q11EdgeS005G007082P05AtanValue q11EdgeS005G007082P05
    q11EdgeS005G007082P05LogArgument_exact q11EdgeS005G007082P05AtanArgument_exact q11EdgeS005G007082P05LogValue_exact q11EdgeS005G007082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P05U = N3.frac (555314016521630533) (1952093233982022500) := by simp only [q11EdgeS005G007082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (1952093233982022500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1952093233982022500 ≤ (555314016521630533 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P05LogValue.lo = N3.frac (362989850751) (1099511627776) := by simp only [q11EdgeS005G007082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P05LogValue.hi = N3.frac (362989851669) (1099511627776) := by simp only [q11EdgeS005G007082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (362989850751 : Int) * (2199023255552 : Int) = (362989850751 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.lo) = N3.frac (362989850751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (362989851669 : Int) * (2199023255552 : Int) = (362989851669 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.hi) = N3.frac (362989851669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P05AtanValue.lo = N3.frac (133913013523) (549755813888) := by simp only [q11EdgeS005G007082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P05AtanValue.hi = N3.frac (33478253381) (137438953472) := by simp only [q11EdgeS005G007082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((362989850751 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1836033404801 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1836033404801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (555314016521630533 : Int) * (-1836033404801 : Int) * (4292698418532179194591313920000 : Int) = (-1019575084487928074368150388933 : Int) * 1952093233982022500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1019575084487928074368150388933) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (133913013523 : Int) * (6707341278956529991548928 : Int) = (1870156807470791042659375 : Int) * 780837293592809 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P05AtanValue.lo) = N3.frac (1870156807470791042659375) (6707341278956529991548928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1019575084487928074368150388933 : Int) * 6707341278956529991548928 + (1870156807470791042659375 : Int) * 4292698418532179194591313920000) * (4292698418532179194591313920000 : Int) = (177325272293378192933849611067 : Int) * 4292698418532179194591313920000 * 6707341278956529991548928 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P05AtanValue.lo)) = N3.frac (177325272293378192933849611067) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((362989851669 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1836033403883 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1836033403883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (555314016521630533 : Int) * (-1836033403883 : Int) * (4292698418532179194591313920000 : Int) = (-1019575083978149807201293559639 : Int) * 1952093233982022500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1019575083978149807201293559639) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1676835319739132497887232 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (33478253381 : Int) * (1676835319739132497887232 : Int) = (467539201871189125615625 : Int) * 780837293592809 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P05AtanValue.hi) = N3.frac (467539201871189125615625) (1676835319739132497887232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1676835319739132497887232 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1019575083978149807201293559639 : Int) * 1676835319739132497887232 + (467539201871189125615625 : Int) * 4292698418532179194591313920000) * (4292698418532179194591313920000 : Int) = (177325272812094354374706440361 : Int) * 4292698418532179194591313920000 * 1676835319739132497887232 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P05AtanValue.hi)) = N3.frac (177325272812094354374706440361) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4292698418532179194591313920000 : Nat) := by decide +kernel
  have hInt79 : (45419263077 : Int) * 4292698418532179194591313920000 ≤ (177325272293378192933849611067 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (177325272293378192933849611067 : Int) * 1099511627776 < ((45419263077 : Int)+1) * 4292698418532179194591313920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P05AtanValue.lo))) = N3.frac (45419263077) 1099511627776 := root129_rdn_cert (45419263077 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4292698418532179194591313920000 : Nat) := by decide +kernel
  have hInt83 : ((45419263211 : Int)-1) * 4292698418532179194591313920000 < (177325272812094354374706440361 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (177325272812094354374706440361 : Int) * 1099511627776 ≤ (45419263211 : Int) * 4292698418532179194591313920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P05AtanValue.hi))) = N3.frac (45419263211) 1099511627776 := root129_rup_cert (45419263211 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P05.g.lo = N3.frac (45419263077) (1099511627776) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (45419263077 : Int) * 1099511627776 = (45419263077 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P05AtanValue.lo))) = q11EdgeS005G007082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P05.g.hi = N3.frac (45419263211) (1099511627776) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (45419263211 : Int) * 1099511627776 = (45419263211 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P05AtanValue.hi))) = q11EdgeS005G007082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P05.l.lo = N3.frac (362989850751) (2199023255552) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (362989850751 : Int) * 2199023255552 = (362989850751 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.lo) = q11EdgeS005G007082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P05.l.hi = N3.frac (362989851669) (2199023255552) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (362989851669 : Int) * 2199023255552 = (362989851669 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P05LogValue.hi) = q11EdgeS005G007082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P05.a.lo = N3.frac (133913013523) (549755813888) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (133913013523 : Int) * 549755813888 = (133913013523 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P05AtanValue.lo = q11EdgeS005G007082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P05.a.hi = N3.frac (33478253381) (137438953472) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (33478253381 : Int) * 137438953472 = (33478253381 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P05AtanValue.hi = q11EdgeS005G007082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P05_exact : edge (q11EdgeS005G007082X - pinnedEdge 5) q11EdgeS005G007082Y = q11EdgeS005G007082P05 := by
  rw [q11EdgeS005G007082P05U_exact]
  exact q11EdgeS005G007082P05AtU_exact

end Li2Lean.P0.Q11Data
end
