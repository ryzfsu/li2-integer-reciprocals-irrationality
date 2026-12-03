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

def q11EdgeS005G007082P01U : Rat := ((1531360633512641783 : Rat) / 1952093233982022500)
def q11EdgeS005G007082P01LogArgument : Rat := ((7337937518197363772147058875677419089 : Rat) / 3810667994158391243771853190506250000)
def q11EdgeS005G007082P01AtanArgument : Rat := ((1531360633512641783 : Rat) / 2234473568500000000)
theorem q11EdgeS005G007082P01U_exact : q11EdgeS005G007082X - pinnedEdge 1 = q11EdgeS005G007082P01U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (12 : Int) * 3904186467964045000) * (1952093233982022500 : Int) = (1531360633512641783 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 1) = N3.frac (1531360633512641783) (1952093233982022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P01U = N3.frac (1531360633512641783) (1952093233982022500) := by simp only [q11EdgeS005G007082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1531360633512641783 : Int) * 1952093233982022500 = (1531360633512641783 : Int) * 1952093233982022500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 1) = q11EdgeS005G007082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P01LogArgument_exact : q11EdgeS005G007082P01U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P01LogArgument := by
  have hBridge1 : q11EdgeS005G007082P01U = N3.frac (1531360633512641783) (1952093233982022500) := by simp only [q11EdgeS005G007082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1531360633512641783 : Int) * (1531360633512641783 : Int) * (3810667994158391243771853190506250000 : Int) = (2345065389872239579897058875677419089 : Int) * 1952093233982022500 * 1952093233982022500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P01U * q11EdgeS005G007082P01U) = N3.frac (2345065389872239579897058875677419089) (3810667994158391243771853190506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01U ^ 2) = (q11EdgeS005G007082P01U * q11EdgeS005G007082P01U) := pow_two q11EdgeS005G007082P01U
  have hBridge8 : (q11EdgeS005G007082P01U ^ 2) = N3.frac (2345065389872239579897058875677419089) (3810667994158391243771853190506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2345065389872239579897058875677419089 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 3810667994158391243771853190506250000) * (3810667994158391243771853190506250000 : Int) = (7337937518197363772147058875677419089 : Int) * 3810667994158391243771853190506250000 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P01U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (7337937518197363772147058875677419089) (3810667994158391243771853190506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P01LogArgument = N3.frac (7337937518197363772147058875677419089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7337937518197363772147058875677419089 : Int) * 3810667994158391243771853190506250000 = (7337937518197363772147058875677419089 : Int) * 3810667994158391243771853190506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P01U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P01AtanArgument_exact : q11EdgeS005G007082P01U / q11EdgeS005G007082Y = q11EdgeS005G007082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P01U = N3.frac (1531360633512641783) (1952093233982022500) := by simp only [q11EdgeS005G007082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1531360633512641783 : Int) * 780837293592809 * (2234473568500000000 : Int) = (1531360633512641783 : Int) * 1952093233982022500 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P01U / q11EdgeS005G007082Y) = N3.frac (1531360633512641783) (2234473568500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P01AtanArgument = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1531360633512641783 : Int) * 2234473568500000000 = (1531360633512641783 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P01U / q11EdgeS005G007082Y) = q11EdgeS005G007082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P01LogK : Int := 1
def q11EdgeS005G007082P01LogDown : Rat := ((1058626418979 : Rat) / 1099511627776)
def q11EdgeS005G007082P01LogUp : Rat := ((264656604745 : Rat) / 274877906944)
def q11EdgeS005G007082P01LogY : Rat := ((-40885208797 : Rat) / 2158138046755)
theorem q11EdgeS005G007082P01LogK_exact : logRed q11EdgeS005G007082P01LogArgument = q11EdgeS005G007082P01LogK := by
  have hBridge1 : q11EdgeS005G007082P01LogArgument = N3.frac (7337937518197363772147058875677419089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3810667994158391243771853190506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-444032567984523573408367968456786191 : Int) * 7337937518197363772147058875677419089 + (855042539762052506926297620152635580 : Int) * 3810667994158391243771853190506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P01LogArgument.num = (7337937518197363772147058875677419089 : Int) ∧ q11EdgeS005G007082P01LogArgument.den = (3810667994158391243771853190506250000 : Nat) := N3.canonical hInt2 (-444032567984523573408367968456786191) (855042539762052506926297620152635580) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 122 ≤ 7337937518197363772147058875677419089 := by decide +kernel
  have hInt6 : (7337937518197363772147058875677419089 : Nat) < 2 ^ (122 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 7337937518197363772147058875677419089 = 122 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 121 ≤ 3810667994158391243771853190506250000 := by decide +kernel
  have hInt9 : (3810667994158391243771853190506250000 : Nat) < 2 ^ (121 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3810667994158391243771853190506250000 = 121 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7621335988316782487543706381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7337937518197363772147058875677419089 : Int) * 1 * (7621335988316782487543706381012500000 : Int) = (7337937518197363772147058875677419089 : Int) * 3810667994158391243771853190506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P01LogArgument / pow2z (1 : Int)) = N3.frac (7337937518197363772147058875677419089) (7621335988316782487543706381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7621335988316782487543706381012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (7337937518197363772147058875677419089 : Int) * 3 ≤ (4 : Int) * 7621335988316782487543706381012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7621335988316782487543706381012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7621335988316782487543706381012500000 ≤ (7337937518197363772147058875677419089 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (122 : Int) - 121 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7337937518197363772147058875677419089 : Int) - (Nat.log2 3810667994158391243771853190506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G007082P01LogDown_exact : rdn (q11EdgeS005G007082P01LogArgument / pow2z q11EdgeS005G007082P01LogK) = q11EdgeS005G007082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogArgument = N3.frac (7337937518197363772147058875677419089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7621335988316782487543706381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7337937518197363772147058875677419089 : Int) * 1 * (7621335988316782487543706381012500000 : Int) = (7337937518197363772147058875677419089 : Int) * 3810667994158391243771853190506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P01LogArgument / pow2z q11EdgeS005G007082P01LogK) = N3.frac (7337937518197363772147058875677419089) (7621335988316782487543706381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7621335988316782487543706381012500000 : Nat) := by decide +kernel
  have hInt17 : (1058626418979 : Int) * 7621335988316782487543706381012500000 ≤ (7337937518197363772147058875677419089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7337937518197363772147058875677419089 : Int) * 1099511627776 < ((1058626418979 : Int)+1) * 7621335988316782487543706381012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P01LogArgument / pow2z q11EdgeS005G007082P01LogK)) = N3.frac (1058626418979) 1099511627776 := root129_rdn_cert (1058626418979 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P01LogDown = N3.frac (1058626418979) (1099511627776) := by simp only [q11EdgeS005G007082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1058626418979 : Int) * 1099511627776 = (1058626418979 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P01LogArgument / pow2z q11EdgeS005G007082P01LogK)) = q11EdgeS005G007082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P01LogUp_exact : rup (q11EdgeS005G007082P01LogArgument / pow2z q11EdgeS005G007082P01LogK) = q11EdgeS005G007082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G007082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogArgument = N3.frac (7337937518197363772147058875677419089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3810667994158391243771853190506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7621335988316782487543706381012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7337937518197363772147058875677419089 : Int) * 1 * (7621335988316782487543706381012500000 : Int) = (7337937518197363772147058875677419089 : Int) * 3810667994158391243771853190506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P01LogArgument / pow2z q11EdgeS005G007082P01LogK) = N3.frac (7337937518197363772147058875677419089) (7621335988316782487543706381012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7621335988316782487543706381012500000 : Nat) := by decide +kernel
  have hInt17 : ((1058626418980 : Int)-1) * 7621335988316782487543706381012500000 < (7337937518197363772147058875677419089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7337937518197363772147058875677419089 : Int) * 1099511627776 ≤ (1058626418980 : Int) * 7621335988316782487543706381012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P01LogArgument / pow2z q11EdgeS005G007082P01LogK)) = N3.frac (1058626418980) 1099511627776 := root129_rup_cert (1058626418980 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P01LogUp = N3.frac (264656604745) (274877906944) := by simp only [q11EdgeS005G007082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1058626418980 : Int) * 274877906944 = (264656604745 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P01LogArgument / pow2z q11EdgeS005G007082P01LogK)) = q11EdgeS005G007082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P01LogY_exact : logCoordinate q11EdgeS005G007082P01LogDown = q11EdgeS005G007082P01LogY := by
  have hBridge1 : q11EdgeS005G007082P01LogDown = N3.frac (1058626418979) (1099511627776) := by simp only [q11EdgeS005G007082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1058626418979 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-40885208797 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P01LogDown - (1 : Rat)) = N3.frac (-40885208797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1058626418979 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2158138046755 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P01LogDown + (1 : Rat)) = N3.frac (2158138046755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-40885208797 : Int) * 1099511627776 * (2158138046755 : Int) = (-40885208797 : Int) * 1099511627776 * (2158138046755 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P01LogDown - (1 : Rat)) / (q11EdgeS005G007082P01LogDown + (1 : Rat))) = N3.frac (-40885208797) (2158138046755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P01LogDown = ((q11EdgeS005G007082P01LogDown - (1 : Rat)) / (q11EdgeS005G007082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P01LogDown = N3.frac (-40885208797) (2158138046755) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-40885208797 : Int) * 2158138046755 = (-40885208797 : Int) * 2158138046755 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P01LogDown = q11EdgeS005G007082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P01LogH0 : Rat := ((1519068683537743724510501708330108202327359575355348245445482004095946644278147815826151236331487643028129166794436045904578012 : Rat) / 1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125)
def q11EdgeS005G007082P01LogH1 : Rat := ((108727470455358313165255575459857159015199027613631758409219272001754256579788848312081279440910031143 : Rat) / 326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125)
def q11EdgeS005G007082P01LogH2 : Rat := ((14007154170619962070350086002316363632474609346150730724229696141234237949152 : Rat) / 70017816251480851768365705444823212033445944558766438852660840885512742078125)
def q11EdgeS005G007082P01LogH3 : Rat := ((2148193157948143444556888699548329483230752447939103 : Rat) / 15033154446616444561110481195110095858132416639933125)
def q11EdgeS005G007082P01LogH4 : Rat := ((51248202520051720802015156 : Rat) / 461098423056297170036972475)
def q11EdgeS005G007082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P01LogP1 : Rat := ((1671600298374286187209 : Rat) / 4657559828851486566030025)
def q11EdgeS005G007082P01LogP2 : Rat := ((2794247557525002608291786526499450595209681 : Rat) / 21692863559331088832771257135801004124289201500625)
def q11EdgeS005G007082P01LogP3 : Rat := ((4670865050890414766895421751594179419343217336999235141375170329 : Rat) / 101035809886696755798507511464391359355621853620153591417981011378806265625)
def q11EdgeS005G007082P01LogP4 : Rat := ((7807819412734442760551532628386390213881778797149718248115277018171716625464356121761 : Rat) / 470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625)
def q11EdgeS005G007082P01LogP5 : Rat := ((13051553259979438471810672667645498842109165449266231583629441281744071011734086505301261616724082844755049 : Rat) / 2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625)
def q11EdgeS005G007082P01LogP6 : Rat := ((21816980323629516930184283386167497122114918530388600428290801314329168662210794775743061835741727243490303722335415553761968241 : Rat) / 10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625)
theorem q11EdgeS005G007082P01LogH6_exact : hsum (q11EdgeS005G007082P01LogY ^ 2) 6 0 = q11EdgeS005G007082P01LogH6 := by
  have hBridge1 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge8 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P01LogH5_exact : hsum (q11EdgeS005G007082P01LogY ^ 2) 5 1 = q11EdgeS005G007082P01LogH5 := by
  have hBridge1 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge8 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1671600298374286187209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4657559828851486566030025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH6)) = q11EdgeS005G007082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 5 0 q11EdgeS005G007082P01LogH6 q11EdgeS005G007082P01LogH5 q11EdgeS005G007082P01LogH6_exact hBridge32
theorem q11EdgeS005G007082P01LogH4_exact : hsum (q11EdgeS005G007082P01LogY ^ 2) 4 2 = q11EdgeS005G007082P01LogH4 := by
  have hBridge1 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge8 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogH4 = N3.frac (51248202520051720802015156) (461098423056297170036972475) := by simp only [q11EdgeS005G007082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51233158117366352226330275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1671600298374286187209 : Int) * (1 : Int) * (51233158117366352226330275 : Int) = (1671600298374286187209 : Int) * 4657559828851486566030025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH5) = N3.frac (1671600298374286187209) (51233158117366352226330275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51233158117366352226330275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (461098423056297170036972475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51233158117366352226330275 + (1671600298374286187209 : Int) * 9) * (461098423056297170036972475 : Int) = (51248202520051720802015156 : Int) * 9 * 51233158117366352226330275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH5)) = N3.frac (51248202520051720802015156) (461098423056297170036972475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461098423056297170036972475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (461098423056297170036972475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51248202520051720802015156 : Int) * 461098423056297170036972475 = (51248202520051720802015156 : Int) * 461098423056297170036972475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH5)) = q11EdgeS005G007082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 4 1 q11EdgeS005G007082P01LogH5 q11EdgeS005G007082P01LogH4 q11EdgeS005G007082P01LogH5_exact hBridge32
theorem q11EdgeS005G007082P01LogH3_exact : hsum (q11EdgeS005G007082P01LogY ^ 2) 3 3 = q11EdgeS005G007082P01LogH3 := by
  have hBridge1 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge8 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogH3 = N3.frac (2148193157948143444556888699548329483230752447939103) (15033154446616444561110481195110095858132416639933125) := by simp only [q11EdgeS005G007082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P01LogH4 = N3.frac (51248202520051720802015156) (461098423056297170036972475) := by simp only [q11EdgeS005G007082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (461098423056297170036972475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2147593492373777794444354456444299408304630948561875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1671600298374286187209 : Int) * (51248202520051720802015156 : Int) * (2147593492373777794444354456444299408304630948561875 : Int) = (85666510623664301790606157718582132303071339604 : Int) * 4657559828851486566030025 * 461098423056297170036972475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH4) = N3.frac (85666510623664301790606157718582132303071339604) (2147593492373777794444354456444299408304630948561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2147593492373777794444354456444299408304630948561875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15033154446616444561110481195110095858132416639933125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2147593492373777794444354456444299408304630948561875 + (85666510623664301790606157718582132303071339604 : Int) * 7) * (15033154446616444561110481195110095858132416639933125 : Int) = (2148193157948143444556888699548329483230752447939103 : Int) * 7 * 2147593492373777794444354456444299408304630948561875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH4)) = N3.frac (2148193157948143444556888699548329483230752447939103) (15033154446616444561110481195110095858132416639933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15033154446616444561110481195110095858132416639933125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15033154446616444561110481195110095858132416639933125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2148193157948143444556888699548329483230752447939103 : Int) * 15033154446616444561110481195110095858132416639933125 = (2148193157948143444556888699548329483230752447939103 : Int) * 15033154446616444561110481195110095858132416639933125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH4)) = q11EdgeS005G007082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 3 2 q11EdgeS005G007082P01LogH4 q11EdgeS005G007082P01LogH3 q11EdgeS005G007082P01LogH4_exact hBridge32
theorem q11EdgeS005G007082P01LogH2_exact : hsum (q11EdgeS005G007082P01LogY ^ 2) 2 4 = q11EdgeS005G007082P01LogH2 := by
  have hBridge1 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge8 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogH2 = N3.frac (14007154170619962070350086002316363632474609346150730724229696141234237949152) (70017816251480851768365705444823212033445944558766438852660840885512742078125) := by simp only [q11EdgeS005G007082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P01LogH3 = N3.frac (2148193157948143444556888699548329483230752447939103) (15033154446616444561110481195110095858132416639933125) := by simp only [q11EdgeS005G007082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15033154446616444561110481195110095858132416639933125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70017816251480851768365705444823212033445944558766438852660840885512742078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1671600298374286187209 : Int) * (2148193157948143444556888699548329483230752447939103 : Int) * (70017816251480851768365705444823212033445944558766438852660840885512742078125 : Int) = (3590920323791716676944913351721225785420434397442953697527964131689533527 : Int) * 4657559828851486566030025 * 15033154446616444561110481195110095858132416639933125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH3) = N3.frac (3590920323791716676944913351721225785420434397442953697527964131689533527) (70017816251480851768365705444823212033445944558766438852660840885512742078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70017816251480851768365705444823212033445944558766438852660840885512742078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (70017816251480851768365705444823212033445944558766438852660840885512742078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70017816251480851768365705444823212033445944558766438852660840885512742078125 + (3590920323791716676944913351721225785420434397442953697527964131689533527 : Int) * 5) * (70017816251480851768365705444823212033445944558766438852660840885512742078125 : Int) = (14007154170619962070350086002316363632474609346150730724229696141234237949152 : Int) * 5 * 70017816251480851768365705444823212033445944558766438852660840885512742078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH3)) = N3.frac (14007154170619962070350086002316363632474609346150730724229696141234237949152) (70017816251480851768365705444823212033445944558766438852660840885512742078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70017816251480851768365705444823212033445944558766438852660840885512742078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (70017816251480851768365705444823212033445944558766438852660840885512742078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14007154170619962070350086002316363632474609346150730724229696141234237949152 : Int) * 70017816251480851768365705444823212033445944558766438852660840885512742078125 = (14007154170619962070350086002316363632474609346150730724229696141234237949152 : Int) * 70017816251480851768365705444823212033445944558766438852660840885512742078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH3)) = q11EdgeS005G007082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 2 3 q11EdgeS005G007082P01LogH3 q11EdgeS005G007082P01LogH2 q11EdgeS005G007082P01LogH3_exact hBridge32
theorem q11EdgeS005G007082P01LogH1_exact : hsum (q11EdgeS005G007082P01LogY ^ 2) 1 5 = q11EdgeS005G007082P01LogH1 := by
  have hBridge1 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge8 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogH1 = N3.frac (108727470455358313165255575459857159015199027613631758409219272001754256579788848312081279440910031143) (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125) := by simp only [q11EdgeS005G007082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P01LogH2 = N3.frac (14007154170619962070350086002316363632474609346150730724229696141234237949152) (70017816251480851768365705444823212033445944558766438852660840885512742078125) := by simp only [q11EdgeS005G007082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (70017816251480851768365705444823212033445944558766438852660840885512742078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1671600298374286187209 : Int) * (14007154170619962070350086002316363632474609346150730724229696141234237949152 : Int) * (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 : Int) = (23414363090982955769715888976853193655953152346647657537212629373517786445840574936652757694796768 : Int) * 4657559828851486566030025 * 70017816251480851768365705444823212033445944558766438852660840885512742078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH2) = N3.frac (23414363090982955769715888976853193655953152346647657537212629373517786445840574936652757694796768) (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 + (23414363090982955769715888976853193655953152346647657537212629373517786445840574936652757694796768 : Int) * 3) * (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 : Int) = (108727470455358313165255575459857159015199027613631758409219272001754256579788848312081279440910031143 : Int) * 3 * 326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH2)) = N3.frac (108727470455358313165255575459857159015199027613631758409219272001754256579788848312081279440910031143) (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (108727470455358313165255575459857159015199027613631758409219272001754256579788848312081279440910031143 : Int) * 326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 = (108727470455358313165255575459857159015199027613631758409219272001754256579788848312081279440910031143 : Int) * 326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH2)) = q11EdgeS005G007082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 1 4 q11EdgeS005G007082P01LogH2 q11EdgeS005G007082P01LogH1 q11EdgeS005G007082P01LogH2_exact hBridge32
theorem q11EdgeS005G007082P01LogH0_exact : hsum (q11EdgeS005G007082P01LogY ^ 2) 0 6 = q11EdgeS005G007082P01LogH0 := by
  have hBridge1 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge8 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P01LogH0 = N3.frac (1519068683537743724510501708330108202327359575355348245445482004095946644278147815826151236331487643028129166794436045904578012) (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125) := by simp only [q11EdgeS005G007082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P01LogH1 = N3.frac (108727470455358313165255575459857159015199027613631758409219272001754256579788848312081279440910031143) (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125) := by simp only [q11EdgeS005G007082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1671600298374286187209 : Int) * (108727470455358313165255575459857159015199027613631758409219272001754256579788848312081279440910031143 : Int) * (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 : Int) = (181748872054658342345433801263404011718139203971818741544905477873816376293522785470187332638672638863072775383714918249887 : Int) * 4657559828851486566030025 * 326112168276801990628457578712640917464629223383855332255046178117142216380029023211433880049645703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH1) = N3.frac (181748872054658342345433801263404011718139203971818741544905477873816376293522785470187332638672638863072775383714918249887) (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 + (181748872054658342345433801263404011718139203971818741544905477873816376293522785470187332638672638863072775383714918249887 : Int) * 1) * (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 : Int) = (1519068683537743724510501708330108202327359575355348245445482004095946644278147815826151236331487643028129166794436045904578012 : Int) * 1 * 1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH1)) = N3.frac (1519068683537743724510501708330108202327359575355348245445482004095946644278147815826151236331487643028129166794436045904578012) (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1519068683537743724510501708330108202327359575355348245445482004095946644278147815826151236331487643028129166794436045904578012 : Int) * 1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 = (1519068683537743724510501708330108202327359575355348245445482004095946644278147815826151236331487643028129166794436045904578012 : Int) * 1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P01LogY ^ 2) * q11EdgeS005G007082P01LogH1)) = q11EdgeS005G007082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 0 5 q11EdgeS005G007082P01LogH1 q11EdgeS005G007082P01LogH0 q11EdgeS005G007082P01LogH1_exact hBridge32
theorem q11EdgeS005G007082P01LogP0_exact : (q11EdgeS005G007082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P01LogP0 := by
  have hBridge1 : q11EdgeS005G007082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P01LogP1_exact : (q11EdgeS005G007082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P01LogP1 := by
  have hBridge1 : q11EdgeS005G007082P01LogP1 = N3.frac (1671600298374286187209) (4657559828851486566030025) := by simp only [q11EdgeS005G007082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge10 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1671600298374286187209 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 1 * 4657559828851486566030025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P01LogP0 * (q11EdgeS005G007082P01LogY ^ 2)) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1671600298374286187209 : Int) * 4657559828851486566030025 = (1671600298374286187209 : Int) * 4657559828851486566030025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P01LogP0 * (q11EdgeS005G007082P01LogY ^ 2)) = q11EdgeS005G007082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 0 q11EdgeS005G007082P01LogP0 q11EdgeS005G007082P01LogP1 q11EdgeS005G007082P01LogP0_exact hBridge19
theorem q11EdgeS005G007082P01LogP2_exact : (q11EdgeS005G007082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P01LogP2 := by
  have hBridge1 : q11EdgeS005G007082P01LogP2 = N3.frac (2794247557525002608291786526499450595209681) (21692863559331088832771257135801004124289201500625) := by simp only [q11EdgeS005G007082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P01LogP1 = N3.frac (1671600298374286187209) (4657559828851486566030025) := by simp only [q11EdgeS005G007082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge10 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge9.trans hBridge8
  have hInt11 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21692863559331088832771257135801004124289201500625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1671600298374286187209 : Int) * (1671600298374286187209 : Int) * (21692863559331088832771257135801004124289201500625 : Int) = (2794247557525002608291786526499450595209681 : Int) * 4657559828851486566030025 * 4657559828851486566030025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P01LogP1 * (q11EdgeS005G007082P01LogY ^ 2)) = N3.frac (2794247557525002608291786526499450595209681) (21692863559331088832771257135801004124289201500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21692863559331088832771257135801004124289201500625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21692863559331088832771257135801004124289201500625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2794247557525002608291786526499450595209681 : Int) * 21692863559331088832771257135801004124289201500625 = (2794247557525002608291786526499450595209681 : Int) * 21692863559331088832771257135801004124289201500625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P01LogP1 * (q11EdgeS005G007082P01LogY ^ 2)) = q11EdgeS005G007082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 1 q11EdgeS005G007082P01LogP1 q11EdgeS005G007082P01LogP2 q11EdgeS005G007082P01LogP1_exact hBridge19
theorem q11EdgeS005G007082P01LogP3_exact : (q11EdgeS005G007082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P01LogP3 := by
  have hBridge1 : q11EdgeS005G007082P01LogP3 = N3.frac (4670865050890414766895421751594179419343217336999235141375170329) (101035809886696755798507511464391359355621853620153591417981011378806265625) := by simp only [q11EdgeS005G007082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P01LogP2 = N3.frac (2794247557525002608291786526499450595209681) (21692863559331088832771257135801004124289201500625) := by simp only [q11EdgeS005G007082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge10 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge9.trans hBridge8
  have hInt11 : (21692863559331088832771257135801004124289201500625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (101035809886696755798507511464391359355621853620153591417981011378806265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2794247557525002608291786526499450595209681 : Int) * (1671600298374286187209 : Int) * (101035809886696755798507511464391359355621853620153591417981011378806265625 : Int) = (4670865050890414766895421751594179419343217336999235141375170329 : Int) * 21692863559331088832771257135801004124289201500625 * 4657559828851486566030025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P01LogP2 * (q11EdgeS005G007082P01LogY ^ 2)) = N3.frac (4670865050890414766895421751594179419343217336999235141375170329) (101035809886696755798507511464391359355621853620153591417981011378806265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101035809886696755798507511464391359355621853620153591417981011378806265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (101035809886696755798507511464391359355621853620153591417981011378806265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4670865050890414766895421751594179419343217336999235141375170329 : Int) * 101035809886696755798507511464391359355621853620153591417981011378806265625 = (4670865050890414766895421751594179419343217336999235141375170329 : Int) * 101035809886696755798507511464391359355621853620153591417981011378806265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P01LogP2 * (q11EdgeS005G007082P01LogY ^ 2)) = q11EdgeS005G007082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 2 q11EdgeS005G007082P01LogP2 q11EdgeS005G007082P01LogP3 q11EdgeS005G007082P01LogP2_exact hBridge19
theorem q11EdgeS005G007082P01LogP4_exact : (q11EdgeS005G007082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P01LogP4 := by
  have hBridge1 : q11EdgeS005G007082P01LogP4 = N3.frac (7807819412734442760551532628386390213881778797149718248115277018171716625464356121761) (470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625) := by simp only [q11EdgeS005G007082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P01LogP3 = N3.frac (4670865050890414766895421751594179419343217336999235141375170329) (101035809886696755798507511464391359355621853620153591417981011378806265625) := by simp only [q11EdgeS005G007082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge10 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge9.trans hBridge8
  have hInt11 : (101035809886696755798507511464391359355621853620153591417981011378806265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4670865050890414766895421751594179419343217336999235141375170329 : Int) * (1671600298374286187209 : Int) * (470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625 : Int) = (7807819412734442760551532628386390213881778797149718248115277018171716625464356121761 : Int) * 101035809886696755798507511464391359355621853620153591417981011378806265625 * 4657559828851486566030025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P01LogP3 * (q11EdgeS005G007082P01LogY ^ 2)) = N3.frac (7807819412734442760551532628386390213881778797149718248115277018171716625464356121761) (470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7807819412734442760551532628386390213881778797149718248115277018171716625464356121761 : Int) * 470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625 = (7807819412734442760551532628386390213881778797149718248115277018171716625464356121761 : Int) * 470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P01LogP3 * (q11EdgeS005G007082P01LogY ^ 2)) = q11EdgeS005G007082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 3 q11EdgeS005G007082P01LogP3 q11EdgeS005G007082P01LogP4 q11EdgeS005G007082P01LogP3_exact hBridge19
theorem q11EdgeS005G007082P01LogP5_exact : (q11EdgeS005G007082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P01LogP5 := by
  have hBridge1 : q11EdgeS005G007082P01LogP5 = N3.frac (13051553259979438471810672667645498842109165449266231583629441281744071011734086505301261616724082844755049) (2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625) := by simp only [q11EdgeS005G007082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P01LogP4 = N3.frac (7807819412734442760551532628386390213881778797149718248115277018171716625464356121761) (470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625) := by simp only [q11EdgeS005G007082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge10 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge9.trans hBridge8
  have hInt11 : (470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7807819412734442760551532628386390213881778797149718248115277018171716625464356121761 : Int) * (1671600298374286187209 : Int) * (2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625 : Int) = (13051553259979438471810672667645498842109165449266231583629441281744071011734086505301261616724082844755049 : Int) * 470580329403754676231540517622858466759926729269632514076545711568747786984168864662963751875390625 * 4657559828851486566030025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P01LogP4 * (q11EdgeS005G007082P01LogY ^ 2)) = N3.frac (13051553259979438471810672667645498842109165449266231583629441281744071011734086505301261616724082844755049) (2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13051553259979438471810672667645498842109165449266231583629441281744071011734086505301261616724082844755049 : Int) * 2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625 = (13051553259979438471810672667645498842109165449266231583629441281744071011734086505301261616724082844755049 : Int) * 2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P01LogP4 * (q11EdgeS005G007082P01LogY ^ 2)) = q11EdgeS005G007082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 4 q11EdgeS005G007082P01LogP4 q11EdgeS005G007082P01LogP5 q11EdgeS005G007082P01LogP4_exact hBridge19
theorem q11EdgeS005G007082P01LogP6_exact : (q11EdgeS005G007082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P01LogP6 := by
  have hBridge1 : q11EdgeS005G007082P01LogP6 = N3.frac (21816980323629516930184283386167497122114918530388600428290801314329168662210794775743061835741727243490303722335415553761968241) (10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625) := by simp only [q11EdgeS005G007082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P01LogP5 = N3.frac (13051553259979438471810672667645498842109165449266231583629441281744071011734086505301261616724082844755049) (2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625) := by simp only [q11EdgeS005G007082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge10 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge9.trans hBridge8
  have hInt11 : (2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13051553259979438471810672667645498842109165449266231583629441281744071011734086505301261616724082844755049 : Int) * (1671600298374286187209 : Int) * (10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625 : Int) = (21816980323629516930184283386167497122114918530388600428290801314329168662210794775743061835741727243490303722335415553761968241 : Int) * 2191756038478627801108450612595735639705110297476733660467441700747579838242213987071689825395164459436170409839902353515625 * 4657559828851486566030025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P01LogP5 * (q11EdgeS005G007082P01LogY ^ 2)) = N3.frac (21816980323629516930184283386167497122114918530388600428290801314329168662210794775743061835741727243490303722335415553761968241) (10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21816980323629516930184283386167497122114918530388600428290801314329168662210794775743061835741727243490303722335415553761968241 : Int) * 10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625 = (21816980323629516930184283386167497122114918530388600428290801314329168662210794775743061835741727243490303722335415553761968241 : Int) * 10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P01LogP5 * (q11EdgeS005G007082P01LogY ^ 2)) = q11EdgeS005G007082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01LogY ^ 2) 5 q11EdgeS005G007082P01LogP5 q11EdgeS005G007082P01LogP6 q11EdgeS005G007082P01LogP5_exact hBridge19
def q11EdgeS005G007082P01LogPositive : QI := ⟨((720458634305 : Rat) / 1099511627776), ((720458634307 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P01LogPositive_exact : logPos q11EdgeS005G007082P01LogArgument q11EdgeS005G007082P01LogK = q11EdgeS005G007082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P01LogArgument q11EdgeS005G007082P01LogK q11EdgeS005G007082P01LogDown q11EdgeS005G007082P01LogUp q11EdgeS005G007082P01LogY q11EdgeS005G007082P01LogH0 q11EdgeS005G007082P01LogP6 q11EdgeS005G007082P01LogPositive
    q11EdgeS005G007082P01LogDown_exact q11EdgeS005G007082P01LogUp_exact q11EdgeS005G007082P01LogY_exact q11EdgeS005G007082P01LogH0_exact q11EdgeS005G007082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P01LogDown = N3.frac (1058626418979) (1099511627776) := by simp only [q11EdgeS005G007082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P01LogUp = N3.frac (264656604745) (274877906944) := by simp only [q11EdgeS005G007082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P01LogY = N3.frac (-40885208797) (2158138046755) := by simp only [q11EdgeS005G007082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P01LogH0 = N3.frac (1519068683537743724510501708330108202327359575355348245445482004095946644278147815826151236331487643028129166794436045904578012) (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125) := by simp only [q11EdgeS005G007082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P01LogP6 = N3.frac (21816980323629516930184283386167497122114918530388600428290801314329168662210794775743061835741727243490303722335415553761968241) (10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625) := by simp only [q11EdgeS005G007082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1058626418979 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2158138046755 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-40885208797 : Int) * 1 < (0 : Int) * 2158138046755 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G007082P01LogY) = N3.frac (40885208797) (2158138046755) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-40885208797) (2158138046755))
  have hInt18 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-40885208797 : Int) * (1519068683537743724510501708330108202327359575355348245445482004095946644278147815826151236331487643028129166794436045904578012 : Int) * (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 : Int) = (-62107440303424568806888308964301668053756417584100668485686136017768787772683558794481694350312564590830462328676156914671748758795171564 : Int) * 2158138046755 * 1518886934665689066168156274528844798315641436151376426703937098618072827901854293040681048998848970389266094019052330986328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0) = N3.frac (-62107440303424568806888308964301668053756417584100668485686136017768787772683558794481694350312564590830462328676156914671748758795171564) (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-62107440303424568806888308964301668053756417584100668485686136017768787772683558794481694350312564590830462328676156914671748758795171564 : Int) * (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 : Int) = (-124214880606849137613776617928603336107512835168201336971372272035537575545367117588963388700625129181660924657352313829343497517590343128 : Int) * 1 * 3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) = N3.frac (-124214880606849137613776617928603336107512835168201336971372272035537575545367117588963388700625129181660924657352313829343497517590343128) (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22030780083575642506600544601440734697466238318840536409462037926752453462025000749540837857005929586127936690089113832405621261010380347618189546358094482421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40885208797 : Int) * (21816980323629516930184283386167497122114918530388600428290801314329168662210794775743061835741727243490303722335415553761968241 : Int) * (22030780083575642506600544601440734697466238318840536409462037926752453462025000749540837857005929586127936690089113832405621261010380347618189546358094482421875 : Int) = (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077 : Int) * 2158138046755 * 10208234879460729905786431570361175525026424003576269044080396513463696239549965326305458235568916251927938496610665964536991651638280626758056640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) = N3.frac (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077) (22030780083575642506600544601440734697466238318840536409462037926752453462025000749540837857005929586127936690089113832405621261010380347618189546358094482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2158138046755 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-40885208797 : Int) * (-40885208797 : Int) * (4657559828851486566030025 : Int) = (1671600298374286187209 : Int) * 2158138046755 * 2158138046755 := by decide +kernel
  have hBridge37 : (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) = N3.frac (1671600298374286187209) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G007082P01LogY ^ 2) = (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogY) := pow_two q11EdgeS005G007082P01LogY
  have hBridge39 : (q11EdgeS005G007082P01LogY ^ 2) = N3.frac (1671600298374286187209) (4657559828851486566030025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4657559828851486566030025 - (1671600298374286187209 : Int) * 1) * (4657559828851486566030025 : Int) = (4655888228553112279842816 : Int) * 1 * 4657559828851486566030025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2)) = N3.frac (4655888228553112279842816) (4657559828851486566030025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22030780083575642506600544601440734697466238318840536409462037926752453462025000749540837857005929586127936690089113832405621261010380347618189546358094482421875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4657559828851486566030025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22022873226784882943380299179286415278870589508995661944019150728210647731999037850986070804607287310600969984988224960971283342629988757635983422259200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4655888228553112279842816 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077 : Int) * 4657559828851486566030025 * (22022873226784882943380299179286415278870589508995661944019150728210647731999037850986070804607287310600969984988224960971283342629988757635983422259200000000000 : Int) = (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077 : Int) * 22030780083575642506600544601440734697466238318840536409462037926752453462025000749540837857005929586127936690089113832405621261010380347618189546358094482421875 * (4655888228553112279842816 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))) = N3.frac (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077) (22022873226784882943380299179286415278870589508995661944019150728210647731999037850986070804607287310600969984988224960971283342629988757635983422259200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22022873226784882943380299179286415278870589508995661944019150728210647731999037850986070804607287310600969984988224960971283342629988757635983422259200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077 : Int) * (11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000 : Int) = (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077 : Int) * 1 * 22022873226784882943380299179286415278870589508995661944019150728210647731999037850986070804607287310600969984988224960971283342629988757635983422259200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2)))) = N3.frac (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077) (11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G007082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G007082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G007082P01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G007082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((264656604745 : Int) * 1099511627776 - (1058626418979 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G007082P01LogUp - q11EdgeS005G007082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1058626418979 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1058626418979 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1058626418979 : Int) = (1 : Int) * 1099511627776 * (1058626418979 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P01LogUp - q11EdgeS005G007082P01LogDown) / q11EdgeS005G007082P01LogDown) = N3.frac (1) (1058626418979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (508728371538730795992084911041516192941910617657799790906842381821665962609177774357778235586428336874882406653227996598436645214752740301391217054187520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-124214880606849137613776617928603336107512835168201336971372272035537575545367117588963388700625129181660924657352313829343497517590343128 : Int) * 11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000 - (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077 : Int) * 3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375) * (508728371538730795992084911041516192941910617657799790906842381821665962609177774357778235586428336874882406653227996598436645214752740301391217054187520000000000 : Int) = (-19277686680951972393067612833092371690284107992686963876637043901461821796333794845958527026978723687121142818484651928618329135380999102858879480730655091295039 : Int) * 3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 * 11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) = N3.frac (-19277686680951972393067612833092371690284107992686963876637043901461821796333794845958527026978723687121142818484651928618329135380999102858879480730655091295039) (508728371538730795992084911041516192941910617657799790906842381821665962609177774357778235586428336874882406653227996598436645214752740301391217054187520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G007082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (508728371538730795992084911041516192941910617657799790906842381821665962609177774357778235586428336874882406653227996598436645214752740301391217054187520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-19277686680951972393067612833092371690284107992686963876637043901461821796333794845958527026978723687121142818484651928618329135380999102858879480730655091295039 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 508728371538730795992084911041516192941910617657799790906842381821665962609177774357778235586428336874882406653227996598436645214752740301391217054187520000000000) * (24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 : Int) = (16276657701268144777268676637555670379287883048757284106766830249290965019520762945137937965910901702925026646587710538064892279347850978396922279216722776214443317477533 : Int) * 508728371538730795992084911041516192941910617657799790906842381821665962609177774357778235586428336874882406653227996598436645214752740301391217054187520000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) + ((q11EdgeS005G007082P01LogK : Rat) * L2.lo)) = N3.frac (16276657701268144777268676637555670379287883048757284106766830249290965019520762945137937965910901702925026646587710538064892279347850978396922279216722776214443317477533) (24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-124214880606849137613776617928603336107512835168201336971372272035537575545367117588963388700625129181660924657352313829343497517590343128 : Int) * 11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000 + (891991795851633432562830897931276301452565050343582318059273037570790088741917508033571873978382635715524326732629777383319450370967816077 : Int) * 3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375) * (2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000 : Int) = (-96388433404759861964925963955778403805576512088590569731914134454050373950725590086434930113894852546894203886645246865391073437954520557143303817581888325447621 : Int) * 3277967682421099500176304734691278670943460322980674566031586232679989502550447088825426788841320365199133560164225785350963942297021484375 * 11011436613392441471690149589643207639435294754497830972009575364105323865999518925493035402303643655300484992494112480485641671314994378817991711129600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) = N3.frac (-96388433404759861964925963955778403805576512088590569731914134454050373950725590086434930113894852546894203886645246865391073437954520557143303817581888325447621) (2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1058626418979 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-96388433404759861964925963955778403805576512088590569731914134454050373950725590086434930113894852546894203886645246865391073437954520557143303817581888325447621 : Int) * 1058626418979 + (1 : Int) * 2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000) * (2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000 : Int) = (-96388433402357086243395333734360731260359829669710653776325766325858432767175398923200373725767515567896312694839114783310408155865166997379516998407488325447621 : Int) * 2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000 * 1058626418979 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) + ((q11EdgeS005G007082P01LogUp - q11EdgeS005G007082P01LogDown) / q11EdgeS005G007082P01LogDown)) = N3.frac (-96388433402357086243395333734360731260359829669710653776325766325858432767175398923200373725767515567896312694839114783310408155865166997379516998407488325447621) (2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G007082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-96388433402357086243395333734360731260359829669710653776325766325858432767175398923200373725767515567896312694839114783310408155865166997379516998407488325447621 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000) * (24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 : Int) = (16276657701291609383953113866938431914161136318766383194379808826143891534843299929666264052064925059756064660020486773847662294526620202028827197491327764813413337841507 : Int) * 2543641857693653979960424555207580964709553088288998954534211909108329813045888871788891177932141684374412033266139982992183226073763701506956085270937600000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) + ((q11EdgeS005G007082P01LogUp - q11EdgeS005G007082P01LogDown) / q11EdgeS005G007082P01LogDown)) + ((q11EdgeS005G007082P01LogK : Rat) * L2.hi)) = N3.frac (16276657701291609383953113866938431914161136318766383194379808826143891534843299929666264052064925059756064660020486773847662294526620202028827197491327764813413337841507) (24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (720458634305 : Int) * 24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 ≤ (16276657701268144777268676637555670379287883048757284106766830249290965019520762945137937965910901702925026646587710538064892279347850978396922279216722776214443317477533 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (16276657701268144777268676637555670379287883048757284106766830249290965019520762945137937965910901702925026646587710538064892279347850978396922279216722776214443317477533 : Int) * 1099511627776 < ((720458634305 : Int)+1) * 24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) + ((q11EdgeS005G007082P01LogK : Rat) * L2.lo))) = N3.frac (720458634305) 1099511627776 := root129_rdn_cert (720458634305 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((720458634307 : Int)-1) * 24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 < (16276657701291609383953113866938431914161136318766383194379808826143891534843299929666264052064925059756064660020486773847662294526620202028827197491327764813413337841507 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (16276657701291609383953113866938431914161136318766383194379808826143891534843299929666264052064925059756064660020486773847662294526620202028827197491327764813413337841507 : Int) * 1099511627776 ≤ (720458634307 : Int) * 24840252516539589648051021046949032858491729377822255415373163174886033330526258513563390409493571136468867512364648271408039317126598647528868020224000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) + ((q11EdgeS005G007082P01LogUp - q11EdgeS005G007082P01LogDown) / q11EdgeS005G007082P01LogDown)) + ((q11EdgeS005G007082P01LogK : Rat) * L2.hi))) = N3.frac (720458634307) 1099511627776 := root129_rup_cert (720458634307 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G007082P01LogPositive.lo = N3.frac (720458634305) (1099511627776) := by simp only [q11EdgeS005G007082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G007082P01LogPositive.hi = N3.frac (720458634307) (1099511627776) := by simp only [q11EdgeS005G007082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (720458634305 : Int) * 1099511627776 = (720458634305 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) + ((q11EdgeS005G007082P01LogK : Rat) * L2.lo))) = q11EdgeS005G007082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (720458634307 : Int) * 1099511627776 = (720458634307 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G007082P01LogY * q11EdgeS005G007082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G007082P01LogY) * q11EdgeS005G007082P01LogP6) / ((1 : Rat) - (q11EdgeS005G007082P01LogY ^ 2))))) + ((q11EdgeS005G007082P01LogUp - q11EdgeS005G007082P01LogDown) / q11EdgeS005G007082P01LogDown)) + ((q11EdgeS005G007082P01LogK : Rat) * L2.hi))) = q11EdgeS005G007082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G007082P01LogValue : QI := ⟨((720458634305 : Rat) / 1099511627776), ((720458634307 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P01LogValue_exact : logI q11EdgeS005G007082P01LogArgument = q11EdgeS005G007082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P01LogArgument q11EdgeS005G007082P01LogK q11EdgeS005G007082P01LogPositive q11EdgeS005G007082P01LogValue q11EdgeS005G007082P01LogK_exact q11EdgeS005G007082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P01LogArgument = N3.frac (7337937518197363772147058875677419089) (3810667994158391243771853190506250000) := by simp only [q11EdgeS005G007082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3810667994158391243771853190506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3810667994158391243771853190506250000 < (7337937518197363772147058875677419089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P01LogPositive.lo = N3.frac (720458634305) (1099511627776) := by simp only [q11EdgeS005G007082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P01LogPositive.hi = N3.frac (720458634307) (1099511627776) := by simp only [q11EdgeS005G007082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P01LogValue.lo = N3.frac (720458634305) (1099511627776) := by simp only [q11EdgeS005G007082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P01LogValue.hi = N3.frac (720458634307) (1099511627776) := by simp only [q11EdgeS005G007082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (720458634305 : Int) * 1099511627776 = (720458634305 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P01LogPositive.lo = q11EdgeS005G007082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (720458634307 : Int) * 1099511627776 = (720458634307 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P01LogPositive.hi = q11EdgeS005G007082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P01AtanMagnitude : Rat := ((1531360633512641783 : Rat) / 2234473568500000000)
def q11EdgeS005G007082P01AtanReduced : Rat := ((1531360633512641783 : Rat) / 2234473568500000000)
def q11EdgeS005G007082P01AtanRatio : Rat := ((-577978171449432868 : Rat) / 13531976174537925349)
def q11EdgeS005G007082P01AtanDown : Rat := ((-5870296695 : Rat) / 137438953472)
def q11EdgeS005G007082P01AtanUp : Rat := ((-46962373559 : Rat) / 1099511627776)
def q11EdgeS005G007082P01AtanIndex : Nat := 3
theorem q11EdgeS005G007082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P01AtanArgument = q11EdgeS005G007082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P01AtanArgument = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2234473568500000000 ≤ (1531360633512641783 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P01AtanMagnitude = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1531360633512641783 : Int) * 2234473568500000000 = (1531360633512641783 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P01AtanArgument = q11EdgeS005G007082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P01AtanMagnitude = q11EdgeS005G007082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P01AtanMagnitude = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1531360633512641783 : Int) * 1 ≤ (1 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P01AtanReduced = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1531360633512641783 : Int) * 2234473568500000000 = (1531360633512641783 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P01AtanMagnitude = q11EdgeS005G007082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P01AtanIndex_exact : atIdx q11EdgeS005G007082P01AtanReduced = q11EdgeS005G007082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P01AtanReduced = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 2234473568500000000 ≤ (1531360633512641783 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2234473568500000000 ≤ (1531360633512641783 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2234473568500000000 ≤ (1531360633512641783 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G007082P01AtanIndex]
theorem q11EdgeS005G007082P01AtanRatio_exact : (q11EdgeS005G007082P01AtanReduced - (q11EdgeS005G007082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P01AtanReduced * ((q11EdgeS005G007082P01AtanIndex : Rat) / 4)) = q11EdgeS005G007082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P01AtanReduced = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G007082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G007082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G007082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1531360633512641783 : Int) * 4 - (3 : Int) * 2234473568500000000) * (2234473568500000000 : Int) = (-144494542862358217 : Int) * 2234473568500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P01AtanReduced - ((q11EdgeS005G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-144494542862358217) (2234473568500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1531360633512641783 : Int) * (3 : Int) * (8937894274000000000 : Int) = (4594081900537925349 : Int) * 2234473568500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P01AtanReduced * ((q11EdgeS005G007082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4594081900537925349) (8937894274000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 8937894274000000000 + (4594081900537925349 : Int) * 1) * (8937894274000000000 : Int) = (13531976174537925349 : Int) * 1 * 8937894274000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P01AtanReduced * ((q11EdgeS005G007082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13531976174537925349) (8937894274000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2234473568500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8937894274000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13531976174537925349 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13531976174537925349 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-144494542862358217 : Int) * 8937894274000000000 * (13531976174537925349 : Int) = (-577978171449432868 : Int) * 2234473568500000000 * (13531976174537925349 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P01AtanReduced - ((q11EdgeS005G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P01AtanReduced * ((q11EdgeS005G007082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-577978171449432868) (13531976174537925349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P01AtanRatio = N3.frac (-577978171449432868) (13531976174537925349) := by simp only [q11EdgeS005G007082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (13531976174537925349 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (13531976174537925349 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-577978171449432868 : Int) * 13531976174537925349 = (-577978171449432868 : Int) * 13531976174537925349 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P01AtanReduced - ((q11EdgeS005G007082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P01AtanReduced * ((q11EdgeS005G007082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P01AtanDown_exact : rdn q11EdgeS005G007082P01AtanRatio = q11EdgeS005G007082P01AtanDown := by
  have hBridge1 : q11EdgeS005G007082P01AtanRatio = N3.frac (-577978171449432868) (13531976174537925349) := by simp only [q11EdgeS005G007082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13531976174537925349 : Nat) := by decide +kernel
  have hInt3 : (-46962373560 : Int) * 13531976174537925349 ≤ (-577978171449432868 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-577978171449432868 : Int) * 1099511627776 < ((-46962373560 : Int)+1) * 13531976174537925349 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P01AtanRatio) = N3.frac (-46962373560) 1099511627776 := root129_rdn_cert (-46962373560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-46962373560 : Int) * 137438953472 = (-5870296695 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P01AtanRatio) = q11EdgeS005G007082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P01AtanUp_exact : rup q11EdgeS005G007082P01AtanRatio = q11EdgeS005G007082P01AtanUp := by
  have hBridge1 : q11EdgeS005G007082P01AtanRatio = N3.frac (-577978171449432868) (13531976174537925349) := by simp only [q11EdgeS005G007082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13531976174537925349 : Nat) := by decide +kernel
  have hInt3 : ((-46962373559 : Int)-1) * 13531976174537925349 < (-577978171449432868 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-577978171449432868 : Int) * 1099511627776 ≤ (-46962373559 : Int) * 13531976174537925349 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P01AtanRatio) = N3.frac (-46962373559) 1099511627776 := root129_rup_cert (-46962373559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P01AtanUp = N3.frac (-46962373559) (1099511627776) := by simp only [q11EdgeS005G007082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-46962373559 : Int) * 1099511627776 = (-46962373559 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P01AtanRatio) = q11EdgeS005G007082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P01AtanH0 : Rat := ((185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673 : Rat) / (77 * 2 ^ 370))
def q11EdgeS005G007082P01AtanH1 : Rat := ((9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477 : Rat) / (231 * 2 ^ 296))
def q11EdgeS005G007082P01AtanH2 : Rat := ((518303658323682148669176138960846237753786649735500622430100321483533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G007082P01AtanH3 : Rat := ((3919370329325386178728972127677557933902482791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G007082P01AtanH4 : Rat := ((207473981796678438095399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G007082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P01AtanP1 : Rat := ((34460383287327923025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G007082P01AtanP2 : Rat := ((1187518016309549630629372499860325150625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G007082P01AtanP3 : Rat := ((40922326002634412009987678236747775138989517505251530640625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G007082P01AtanP4 : Rat := ((1410199039059767782532871498540968149294189467691761019242974688547928937890625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G007082P01AtanP5 : Rat := ((48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G007082P01AtanP6 : Rat := ((1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G007082P01AtanH6_exact : hsum (-q11EdgeS005G007082P01AtanDown ^ 2) 6 0 = q11EdgeS005G007082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge8 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (-34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P01AtanH5_exact : hsum (-q11EdgeS005G007082P01AtanDown ^ 2) 5 1 = q11EdgeS005G007082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge8 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (-34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-34460383287327923025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH6)) = q11EdgeS005G007082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P01AtanDown ^ 2) 5 0 q11EdgeS005G007082P01AtanH6 q11EdgeS005G007082P01AtanH5 q11EdgeS005G007082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b1b43179e699b38 : q11EdgeS005G007082P01AtanH4 = N3.frac (207473981796678438095399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanH4_exact : hsum (-q11EdgeS005G007082P01AtanDown ^ 2) 4 2 = q11EdgeS005G007082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge8 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (-34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P01AtanH4 = N3.frac (207473981796678438095399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9b1b43179e699b38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34460383287327923025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-34460383287327923025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH5) = N3.frac (-34460383287327923025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-34460383287327923025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207473981796678438095399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH5)) = N3.frac (207473981796678438095399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207473981796678438095399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207473981796678438095399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH5)) = q11EdgeS005G007082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P01AtanDown ^ 2) 4 1 q11EdgeS005G007082P01AtanH5 q11EdgeS005G007082P01AtanH4 q11EdgeS005G007082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ff4bc8584422044 : q11EdgeS005G007082P01AtanH3 = N3.frac (3919370329325386178728972127677557933902482791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanH3_exact : hsum (-q11EdgeS005G007082P01AtanDown ^ 2) 3 3 = q11EdgeS005G007082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge8 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (-34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P01AtanH3 = N3.frac (3919370329325386178728972127677557933902482791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5ff4bc8584422044
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P01AtanH4 = N3.frac (207473981796678438095399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9b1b43179e699b38
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34460383287327923025 : Int) * (207473981796678438095399 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-794403659429070597330612615507670164295775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH4) = N3.frac (-794403659429070597330612615507670164295775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-794403659429070597330612615507670164295775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3919370329325386178728972127677557933902482791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH4)) = N3.frac (3919370329325386178728972127677557933902482791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3919370329325386178728972127677557933902482791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3919370329325386178728972127677557933902482791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH4)) = q11EdgeS005G007082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P01AtanDown ^ 2) 3 2 q11EdgeS005G007082P01AtanH4 q11EdgeS005G007082P01AtanH3 q11EdgeS005G007082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a496b2ca56e4ace : q11EdgeS005G007082P01AtanH2 = N3.frac (518303658323682148669176138960846237753786649735500622430100321483533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanH2_exact : hsum (-q11EdgeS005G007082P01AtanDown ^ 2) 2 4 = q11EdgeS005G007082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge8 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (-34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P01AtanH2 = N3.frac (518303658323682148669176138960846237753786649735500622430100321483533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1a496b2ca56e4ace
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P01AtanH3 = N3.frac (3919370329325386178728972127677557933902482791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5ff4bc8584422044
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-34460383287327923025 : Int) * (3919370329325386178728972127677557933902482791 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-135063003793533475632780292856330542745676079681079566228835162775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH3) = N3.frac (-135063003793533475632780292856330542745676079681079566228835162775) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-135063003793533475632780292856330542745676079681079566228835162775 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518303658323682148669176138960846237753786649735500622430100321483533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH3)) = N3.frac (518303658323682148669176138960846237753786649735500622430100321483533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518303658323682148669176138960846237753786649735500622430100321483533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518303658323682148669176138960846237753786649735500622430100321483533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH3)) = q11EdgeS005G007082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P01AtanDown ^ 2) 2 3 q11EdgeS005G007082P01AtanH3 q11EdgeS005G007082P01AtanH2 q11EdgeS005G007082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c02b70cf7f369f91 : q11EdgeS005G007082P01AtanH1 = N3.frac (9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanH1_exact : hsum (-q11EdgeS005G007082P01AtanDown ^ 2) 1 5 = q11EdgeS005G007082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge8 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (-34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P01AtanH1 = N3.frac (9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c02b70cf7f369f91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P01AtanH2 = N3.frac (518303658323682148669176138960846237753786649735500622430100321483533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1a496b2ca56e4ace
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-34460383287327923025 : Int) * (518303658323682148669176138960846237753786649735500622430100321483533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-3572188545011667691161118998087126240522655788070611908630841451636225797477464725809465 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH2) = N3.frac (-3572188545011667691161118998087126240522655788070611908630841451636225797477464725809465) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-3572188545011667691161118998087126240522655788070611908630841451636225797477464725809465 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH2)) = N3.frac (9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH2)) = q11EdgeS005G007082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P01AtanDown ^ 2) 1 4 q11EdgeS005G007082P01AtanH2 q11EdgeS005G007082P01AtanH1 q11EdgeS005G007082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5a9d76102aae1ae : q11EdgeS005G007082P01AtanH0 = N3.frac (185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanH0_exact : hsum (-q11EdgeS005G007082P01AtanDown ^ 2) 0 6 = q11EdgeS005G007082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge8 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (-34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P01AtanH0 = N3.frac (185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c5a9d76102aae1ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P01AtanH1 = N3.frac (9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c02b70cf7f369f91
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-34460383287327923025 : Int) * (9792519070474679287093411518475871021338623677153106370460533388163051327718625504330171477 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-112484653505675201912533039372275904139737859582192197178100021763902562118799336384215715106692335109502185975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH1) = N3.frac (-112484653505675201912533039372275904139737859582192197178100021763902562118799336384215715106692335109502185975) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-112484653505675201912533039372275904139737859582192197178100021763902562118799336384215715106692335109502185975 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH1)) = N3.frac (185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P01AtanDown ^ 2)) * q11EdgeS005G007082P01AtanH1)) = q11EdgeS005G007082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P01AtanDown ^ 2) 0 5 q11EdgeS005G007082P01AtanH1 q11EdgeS005G007082P01AtanH0 q11EdgeS005G007082P01AtanH1_exact hBridge33
theorem q11EdgeS005G007082P01AtanP0_exact : (q11EdgeS005G007082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_344fbfd8f24c5451 : q11EdgeS005G007082P01AtanP1 = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanP1_exact : (q11EdgeS005G007082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P01AtanP1 = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_344fbfd8f24c5451
  have hBridge2 : q11EdgeS005G007082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge10 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (34460383287327923025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P01AtanP0 * (q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34460383287327923025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (34460383287327923025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P01AtanP0 * (q11EdgeS005G007082P01AtanDown ^ 2)) = q11EdgeS005G007082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01AtanDown ^ 2) 0 q11EdgeS005G007082P01AtanP0 q11EdgeS005G007082P01AtanP1 q11EdgeS005G007082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_027f693414aa53db : q11EdgeS005G007082P01AtanP2 = N3.frac (1187518016309549630629372499860325150625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanP2_exact : (q11EdgeS005G007082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P01AtanP2 = N3.frac (1187518016309549630629372499860325150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_027f693414aa53db
  have hBridge2 : q11EdgeS005G007082P01AtanP1 = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_344fbfd8f24c5451
  have hBridge3 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge10 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34460383287327923025 : Int) * (34460383287327923025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1187518016309549630629372499860325150625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P01AtanP1 * (q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (1187518016309549630629372499860325150625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1187518016309549630629372499860325150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1187518016309549630629372499860325150625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P01AtanP1 * (q11EdgeS005G007082P01AtanDown ^ 2)) = q11EdgeS005G007082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01AtanDown ^ 2) 1 q11EdgeS005G007082P01AtanP1 q11EdgeS005G007082P01AtanP2 q11EdgeS005G007082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b48378dac49a7d59 : q11EdgeS005G007082P01AtanP3 = N3.frac (40922326002634412009987678236747775138989517505251530640625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanP3_exact : (q11EdgeS005G007082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P01AtanP3 = N3.frac (40922326002634412009987678236747775138989517505251530640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b48378dac49a7d59
  have hBridge2 : q11EdgeS005G007082P01AtanP2 = N3.frac (1187518016309549630629372499860325150625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_027f693414aa53db
  have hBridge3 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge10 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1187518016309549630629372499860325150625 : Int) * (34460383287327923025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (40922326002634412009987678236747775138989517505251530640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P01AtanP2 * (q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (40922326002634412009987678236747775138989517505251530640625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40922326002634412009987678236747775138989517505251530640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (40922326002634412009987678236747775138989517505251530640625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P01AtanP2 * (q11EdgeS005G007082P01AtanDown ^ 2)) = q11EdgeS005G007082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01AtanDown ^ 2) 2 q11EdgeS005G007082P01AtanP2 q11EdgeS005G007082P01AtanP3 q11EdgeS005G007082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7741f3e1aba43181 : q11EdgeS005G007082P01AtanP4 = N3.frac (1410199039059767782532871498540968149294189467691761019242974688547928937890625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanP4_exact : (q11EdgeS005G007082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P01AtanP4 = N3.frac (1410199039059767782532871498540968149294189467691761019242974688547928937890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7741f3e1aba43181
  have hBridge2 : q11EdgeS005G007082P01AtanP3 = N3.frac (40922326002634412009987678236747775138989517505251530640625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b48378dac49a7d59
  have hBridge3 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge10 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40922326002634412009987678236747775138989517505251530640625 : Int) * (34460383287327923025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1410199039059767782532871498540968149294189467691761019242974688547928937890625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P01AtanP3 * (q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (1410199039059767782532871498540968149294189467691761019242974688547928937890625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1410199039059767782532871498540968149294189467691761019242974688547928937890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1410199039059767782532871498540968149294189467691761019242974688547928937890625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P01AtanP3 * (q11EdgeS005G007082P01AtanDown ^ 2)) = q11EdgeS005G007082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01AtanDown ^ 2) 3 q11EdgeS005G007082P01AtanP3 q11EdgeS005G007082P01AtanP4 q11EdgeS005G007082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af4abfc09b10d74f : q11EdgeS005G007082P01AtanP5 = N3.frac (48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanP5_exact : (q11EdgeS005G007082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P01AtanP5 = N3.frac (48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_af4abfc09b10d74f
  have hBridge2 : q11EdgeS005G007082P01AtanP4 = N3.frac (1410199039059767782532871498540968149294189467691761019242974688547928937890625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7741f3e1aba43181
  have hBridge3 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge10 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1410199039059767782532871498540968149294189467691761019242974688547928937890625 : Int) * (34460383287327923025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P01AtanP4 * (q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P01AtanP4 * (q11EdgeS005G007082P01AtanDown ^ 2)) = q11EdgeS005G007082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01AtanDown ^ 2) 4 q11EdgeS005G007082P01AtanP4 q11EdgeS005G007082P01AtanP5 q11EdgeS005G007082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_547e09da85c7f5a6 : q11EdgeS005G007082P01AtanP6 = N3.frac (1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanP6_exact : (q11EdgeS005G007082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P01AtanP6 = N3.frac (1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_547e09da85c7f5a6
  have hBridge2 : q11EdgeS005G007082P01AtanP5 = N3.frac (48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_af4abfc09b10d74f
  have hBridge3 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5870296695 : Int) * (-5870296695 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34460383287327923025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P01AtanDown ^ 2) = (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanDown) := pow_two q11EdgeS005G007082P01AtanDown
  have hBridge10 : (q11EdgeS005G007082P01AtanDown ^ 2) = N3.frac (34460383287327923025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48595999397421118622037387723485545080474644940601790120287312390408320139616824498782505869140625 : Int) * (34460383287327923025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P01AtanP5 * (q11EdgeS005G007082P01AtanDown ^ 2)) = N3.frac (1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P01AtanP5 * (q11EdgeS005G007082P01AtanDown ^ 2)) = q11EdgeS005G007082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P01AtanDown ^ 2) 5 q11EdgeS005G007082P01AtanP5 q11EdgeS005G007082P01AtanP6 q11EdgeS005G007082P01AtanP5_exact hBridge19
def q11EdgeS005G007082P01AtanSeries : QI := ⟨((-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995 : Rat) / (1001 * 2 ^ 481)), ((-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS005G007082P01AtanShifted : QI := ⟨((1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Rat) / (477313995361328125 * 2 ^ 481)), ((1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G007082P01AtanPositive : QI := ⟨((1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Rat) / (477313995361328125 * 2 ^ 481)), ((1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS005G007082P01AtanValue : QI := ⟨((660603104919 : Rat) / 1099511627776), ((660603104921 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ee2559423f0fd84e : q11EdgeS005G007082P01AtanSeries.lo = N3.frac (-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d61883864e242fb1 : q11EdgeS005G007082P01AtanSeries.hi = N3.frac (-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanSeries_exact : atser q11EdgeS005G007082P01AtanRatio = q11EdgeS005G007082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P01AtanRatio q11EdgeS005G007082P01AtanDown q11EdgeS005G007082P01AtanUp q11EdgeS005G007082P01AtanH0 q11EdgeS005G007082P01AtanP6 q11EdgeS005G007082P01AtanSeries
    q11EdgeS005G007082P01AtanDown_exact q11EdgeS005G007082P01AtanUp_exact q11EdgeS005G007082P01AtanH0_exact q11EdgeS005G007082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P01AtanDown = N3.frac (-5870296695) (137438953472) := by simp only [q11EdgeS005G007082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P01AtanUp = N3.frac (-46962373559) (1099511627776) := by simp only [q11EdgeS005G007082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P01AtanH0 = N3.frac (185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c5a9d76102aae1ae
  have hBridge7 : q11EdgeS005G007082P01AtanP6 = N3.frac (1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_547e09da85c7f5a6
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-5870296695 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-5870296695 : Int) * (185065400913045527150717233056273370030378079756741012968350378501607714650117847213841522909535550361552506801673 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (-1086388811338701140417388140089786313105840491196443172399059366519986819497089879859928850189613325272427735746826032370735 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanH0) = N3.frac (-1086388811338701140417388140089786313105840491196443172399059366519986819497089879859928850189613325272427735746826032370735) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G007082P01AtanDown) = N3.frac (5870296695) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5870296695) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5870296695 : Int) * (1674636765465888534189002176212962586922656768024936149988153703873234623793179802867208388531447870944423222900390625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (9830614669639895597488093980370761890170722245956164358861482976999057911012671760312124927072434340369834174073411400146484375 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G007082P01AtanDown) * q11EdgeS005G007082P01AtanP6) = N3.frac (9830614669639895597488093980370761890170722245956164358861482976999057911012671760312124927072434340369834174073411400146484375) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9830614669639895597488093980370761890170722245956164358861482976999057911012671760312124927072434340369834174073411400146484375 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (9830614669639895597488093980370761890170722245956164358861482976999057911012671760312124927072434340369834174073411400146484375 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G007082P01AtanDown) * q11EdgeS005G007082P01AtanP6) / (13 : Rat)) = N3.frac (9830614669639895597488093980370761890170722245956164358861482976999057911012671760312124927072434340369834174073411400146484375) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-1086388811338701140417388140089786313105840491196443172399059366519986819497089879859928850189613325272427735746826032370735 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (9830614669639895597488093980370761890170722245956164358861482976999057911012671760312124927072434340369834174073411400146484375 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanH0) - (((-q11EdgeS005G007082P01AtanDown) * q11EdgeS005G007082P01AtanP6) / (13 : Rat))) = N3.frac (-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-1086388811338701140417388140089786313105840491196443172399059366519986819497089879859928850189613325272427735746826032370735 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (9830614669639895597488093980370761890170722245956164358861482976999057911012671760312124927072434340369834174073411400146484375 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-266776957721584784778666216477287698891765469672976339044993254389603766713264105646878959024803351826400442253996487370312107644858112122443204245 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanH0) + (((-q11EdgeS005G007082P01AtanDown) * q11EdgeS005G007082P01AtanP6) / (13 : Rat))) = N3.frac (-266776957721584784778666216477287698891765469672976339044993254389603766713264105646878959024803351826400442253996487370312107644858112122443204245) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-46962373559 : Int) * 137438953472 - (-5870296695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G007082P01AtanUp - q11EdgeS005G007082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-266776957721584784778666216477287698891765469672976339044993254389603766713264105646878959024803351826400442253996487370312107644858112122443204245 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanH0) + (((-q11EdgeS005G007082P01AtanDown) * q11EdgeS005G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P01AtanUp - q11EdgeS005G007082P01AtanDown)) = N3.frac (-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G007082P01AtanSeries.lo = N3.frac (-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ee2559423f0fd84e
  have hBridge53 : q11EdgeS005G007082P01AtanSeries.hi = N3.frac (-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d61883864e242fb1
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanH0) - (((-q11EdgeS005G007082P01AtanDown) * q11EdgeS005G007082P01AtanP6) / (13 : Rat))) = q11EdgeS005G007082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G007082P01AtanDown * q11EdgeS005G007082P01AtanH0) + (((-q11EdgeS005G007082P01AtanDown) * q11EdgeS005G007082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P01AtanUp - q11EdgeS005G007082P01AtanDown)) = q11EdgeS005G007082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f586db974651609c : q11EdgeS005G007082P01AtanShifted.lo = N3.frac (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da79f9c3a1a9949f : q11EdgeS005G007082P01AtanShifted.hi = N3.frac (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanShifted_exact : atanS q11EdgeS005G007082P01AtanReduced = q11EdgeS005G007082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P01AtanReduced q11EdgeS005G007082P01AtanRatio q11EdgeS005G007082P01AtanIndex q11EdgeS005G007082P01AtanSeries q11EdgeS005G007082P01AtanShifted
    q11EdgeS005G007082P01AtanIndex_exact q11EdgeS005G007082P01AtanRatio_exact q11EdgeS005G007082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P01AtanSeries.lo = N3.frac (-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ee2559423f0fd84e
  have hBridge9 : q11EdgeS005G007082P01AtanSeries.hi = N3.frac (-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d61883864e242fb1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-266776957721584786292580875601831620904931942650073670131284480266853077977932484104733877320754802914467681023151375787266570452163467745001797995 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G007082P01AtanSeries.lo) = N3.frac (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-266776957715900678817573228216038690050391309212913878091493212371308675389984262464054651827541498375115463120197086713063104175237267308144428693 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G007082P01AtanSeries.hi) = N3.frac (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G007082P01AtanShifted.lo = N3.frac (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f586db974651609c
  have hBridge21 : q11EdgeS005G007082P01AtanShifted.hi = N3.frac (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da79f9c3a1a9949f
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G007082P01AtanSeries.lo) = q11EdgeS005G007082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G007082P01AtanSeries.hi) = q11EdgeS005G007082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G007082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_75e6fbecf4b1b1b4 : q11EdgeS005G007082P01AtanPositive.lo = N3.frac (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_530ed9160cfc618b : q11EdgeS005G007082P01AtanPositive.hi = N3.frac (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G007082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P01AtanPositive_exact : atanP q11EdgeS005G007082P01AtanMagnitude = q11EdgeS005G007082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P01AtanMagnitude q11EdgeS005G007082P01AtanReduced q11EdgeS005G007082P01AtanShifted q11EdgeS005G007082P01AtanPositive
    q11EdgeS005G007082P01AtanReduced_exact q11EdgeS005G007082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P01AtanMagnitude = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1531360633512641783 : Int) * 1 ≤ (1 : Int) * 2234473568500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P01AtanShifted.lo = N3.frac (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f586db974651609c
  have hBridge10 : q11EdgeS005G007082P01AtanShifted.hi = N3.frac (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_da79f9c3a1a9949f
  have hBridge11 : q11EdgeS005G007082P01AtanPositive.lo = N3.frac (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_75e6fbecf4b1b1b4
  have hBridge12 : q11EdgeS005G007082P01AtanPositive.hi = N3.frac (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_530ed9160cfc618b
  have hInt13 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P01AtanShifted.lo = q11EdgeS005G007082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P01AtanShifted.hi = q11EdgeS005G007082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P01AtanValue_exact : atanI q11EdgeS005G007082P01AtanArgument = q11EdgeS005G007082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P01AtanArgument q11EdgeS005G007082P01AtanMagnitude q11EdgeS005G007082P01AtanPositive q11EdgeS005G007082P01AtanValue
    q11EdgeS005G007082P01AtanMagnitude_exact q11EdgeS005G007082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P01AtanArgument = N3.frac (1531360633512641783) (2234473568500000000) := by simp only [q11EdgeS005G007082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2234473568500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2234473568500000000 ≤ (1531360633512641783 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P01AtanPositive.lo = N3.frac (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_75e6fbecf4b1b1b4
  have hBridge10 : q11EdgeS005G007082P01AtanPositive.hi = N3.frac (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_530ed9160cfc618b
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (660603104919 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1642681712831690916468287602716545683954246581012454500809333202194136729895106989636747318212830581176634907601990915681606945681335458929243018922079089225367552 rfl
  have hInt13 : (1790493987364653502931704516902209050194853615345760282334231538080918472842739799257864058927931970928866376767103167218550727675227859194510669434970793207796377 : Int) * 1099511627776 < ((660603104919 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1337426833297829713045432744709830155330980947376175528878563637505605692741483382201275304054468558924785264185774615398966540317740977677732981077920910774632447 rfl
  have hBridge14 : (rdn q11EdgeS005G007082P01AtanPositive.lo) = N3.frac (660603104919) 1099511627776 := root129_rdn_cert (660603104919 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((660603104921 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1642682509835643718061209399038772354695078852950767421629727960797366194271176323385620935711580423397543107258249882809804865401561932731674297368460945342332927 rfl
  have hInt17 : (1790493987367363896589988412386907129924776191816710271168564939463917737956555227931536362945156509403346562619767828626243369788451534205141303814028646499872103 : Int) * 1099511627776 ≤ (660603104921 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1337426036293876911452510948387603484590148675437862608058168878902376228365414048452401686555718716703877064529515648270768620597514503875301702631539054657667072 rfl
  have hBridge18 : (rup q11EdgeS005G007082P01AtanPositive.hi) = N3.frac (660603104921) 1099511627776 := root129_rup_cert (660603104921 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082P01AtanValue.lo = N3.frac (660603104919) (1099511627776) := by simp only [q11EdgeS005G007082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082P01AtanValue.hi = N3.frac (660603104921) (1099511627776) := by simp only [q11EdgeS005G007082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (660603104919 : Int) * 1099511627776 = (660603104919 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082P01AtanPositive.lo) = q11EdgeS005G007082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (660603104921 : Int) * 1099511627776 = (660603104921 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082P01AtanPositive.hi) = q11EdgeS005G007082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082P01 : EV := ⟨⟨((88108586127 : Rat) / 549755813888), ((88108586129 : Rat) / 549755813888)⟩, ⟨((720458634305 : Rat) / 2199023255552), ((720458634307 : Rat) / 2199023255552)⟩, ⟨((660603104919 : Rat) / 1099511627776), ((660603104921 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082P01AtU_exact : edge q11EdgeS005G007082P01U q11EdgeS005G007082Y = q11EdgeS005G007082P01 := by
  refine q11Edge082_exact q11EdgeS005G007082P01U q11EdgeS005G007082Y q11EdgeS005G007082P01LogArgument q11EdgeS005G007082P01AtanArgument q11EdgeS005G007082P01LogValue q11EdgeS005G007082P01AtanValue q11EdgeS005G007082P01
    q11EdgeS005G007082P01LogArgument_exact q11EdgeS005G007082P01AtanArgument_exact q11EdgeS005G007082P01LogValue_exact q11EdgeS005G007082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P01U = N3.frac (1531360633512641783) (1952093233982022500) := by simp only [q11EdgeS005G007082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1952093233982022500 ≤ (1531360633512641783 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P01LogValue.lo = N3.frac (720458634305) (1099511627776) := by simp only [q11EdgeS005G007082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P01LogValue.hi = N3.frac (720458634307) (1099511627776) := by simp only [q11EdgeS005G007082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (720458634305 : Int) * (2199023255552 : Int) = (720458634305 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.lo) = N3.frac (720458634305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (720458634307 : Int) * (2199023255552 : Int) = (720458634307 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.hi) = N3.frac (720458634307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P01AtanValue.lo = N3.frac (660603104919) (1099511627776) := by simp only [q11EdgeS005G007082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P01AtanValue.hi = N3.frac (660603104921) (1099511627776) := by simp only [q11EdgeS005G007082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((720458634305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1478564621247 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1478564621247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1531360633512641783 : Int) * (-1478564621247 : Int) * (4292698418532179194591313920000 : Int) = (-2264215655082185173067781763401 : Int) * 1952093233982022500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.lo) - (1 : Rat))) = N3.frac (-2264215655082185173067781763401) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (660603104919 : Int) * (13414682557913059983097856 : Int) = (9225626107565861459071875 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P01AtanValue.lo) = N3.frac (9225626107565861459071875) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4292698418532179194591313920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-2264215655082185173067781763401 : Int) * 13414682557913059983097856 + (9225626107565861459071875 : Int) * 4292698418532179194591313920000) * (4292698418532179194591313920000 : Int) = (687984699338890493835218236599 : Int) * 4292698418532179194591313920000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P01AtanValue.lo)) = N3.frac (687984699338890493835218236599) (4292698418532179194591313920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((720458634307 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1478564621245 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1478564621245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1952093233982022500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (858539683706435838918262784000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1531360633512641783 : Int) * (-1478564621245 : Int) * (858539683706435838918262784000 : Int) = (-452843131015824490360151295967 : Int) * 1952093233982022500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.hi) - (1 : Rat))) = N3.frac (-452843131015824490360151295967) (858539683706435838918262784000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (660603104921 : Int) * (13414682557913059983097856 : Int) = (9225626107593792378678125 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P01AtanValue.hi) = N3.frac (9225626107593792378678125) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (858539683706435838918262784000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (858539683706435838918262784000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-452843131015824490360151295967 : Int) * 13414682557913059983097856 + (9225626107593792378678125 : Int) * 858539683706435838918262784000) * (858539683706435838918262784000 : Int) = (137596939870178221875248704033 : Int) * 858539683706435838918262784000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P01AtanValue.hi)) = N3.frac (137596939870178221875248704033) (858539683706435838918262784000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4292698418532179194591313920000 : Nat) := by decide +kernel
  have hInt79 : (176217172254 : Int) * 4292698418532179194591313920000 ≤ (687984699338890493835218236599 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (687984699338890493835218236599 : Int) * 1099511627776 < ((176217172254 : Int)+1) * 4292698418532179194591313920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P01AtanValue.lo))) = N3.frac (176217172254) 1099511627776 := root129_rdn_cert (176217172254 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (858539683706435838918262784000 : Nat) := by decide +kernel
  have hInt83 : ((176217172258 : Int)-1) * 858539683706435838918262784000 < (137596939870178221875248704033 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (137596939870178221875248704033 : Int) * 1099511627776 ≤ (176217172258 : Int) * 858539683706435838918262784000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P01AtanValue.hi))) = N3.frac (176217172258) 1099511627776 := root129_rup_cert (176217172258 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P01.g.lo = N3.frac (88108586127) (549755813888) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (176217172254 : Int) * 549755813888 = (88108586127 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P01AtanValue.lo))) = q11EdgeS005G007082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P01.g.hi = N3.frac (88108586129) (549755813888) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (176217172258 : Int) * 549755813888 = (88108586129 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P01AtanValue.hi))) = q11EdgeS005G007082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P01.l.lo = N3.frac (720458634305) (2199023255552) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (720458634305 : Int) * 2199023255552 = (720458634305 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.lo) = q11EdgeS005G007082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P01.l.hi = N3.frac (720458634307) (2199023255552) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (720458634307 : Int) * 2199023255552 = (720458634307 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P01LogValue.hi) = q11EdgeS005G007082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P01.a.lo = N3.frac (660603104919) (1099511627776) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (660603104919 : Int) * 1099511627776 = (660603104919 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P01AtanValue.lo = q11EdgeS005G007082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P01.a.hi = N3.frac (660603104921) (1099511627776) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (660603104921 : Int) * 1099511627776 = (660603104921 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P01AtanValue.hi = q11EdgeS005G007082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P01_exact : edge (q11EdgeS005G007082X - pinnedEdge 1) q11EdgeS005G007082Y = q11EdgeS005G007082P01 := by
  rw [q11EdgeS005G007082P01U_exact]
  exact q11EdgeS005G007082P01AtU_exact

end Li2Lean.P0.Q11Data
end
