/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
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

def q11EdgeGlobals082Log11K : Int := 3
def q11EdgeGlobals082Log11Down : Rat := ((11 : Rat) / 16)
def q11EdgeGlobals082Log11Up : Rat := ((11 : Rat) / 16)
def q11EdgeGlobals082Log11Y : Rat := ((-5 : Rat) / 27)
theorem q11EdgeGlobals082Log11K_exact : logRed ((11 : Rat) / 2) = q11EdgeGlobals082Log11K := by
  have hBridge1 : ((11 : Rat) / 2) = N3.frac (11) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1 : Int) * 11 + (-5 : Int) * 2 = 1 := by decide +kernel
  have hBridge4 : ((11 : Rat) / 2).num = (11 : Int) ∧ ((11 : Rat) / 2).den = (2 : Nat) := N3.canonical hInt2 (1) (-5) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 3 ≤ 11 := by decide +kernel
  have hInt6 : (11 : Nat) < 2 ^ (3 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 11 = 3 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 1 ≤ 2 := by decide +kernel
  have hInt9 : (2 : Nat) < 2 ^ (1 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 2 = 1 := N3.log2 hInt8 hInt9
  have hInt11 : (3 : Int) - 1 = 2 := by decide +kernel
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge14
  have hInt17 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) * 1 * (8 : Int) = (11 : Int) * 2 * (4 : Int) := by decide +kernel
  have hBridge22 : (((11 : Rat) / 2) / pow2z (2 : Int)) = N3.frac (11) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (8 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 8 < (11 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (((11 : Rat) / 2) / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have he : (Nat.log2 ((11 : Rat) / 2).num.natAbs : Int) - (Nat.log2 ((11 : Rat) / 2).den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11 : Int) - (Nat.log2 2 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt11
  have hNext : (2 : Int) + 1 = 3 := by decide +kernel
  simpa only [q11EdgeGlobals082Log11K, hNext] using (root129_logRed_upper ((11 : Rat) / 2) 2 he hBridge42)
theorem q11EdgeGlobals082Log11Down_exact : rdn (((11 : Rat) / 2) / pow2z q11EdgeGlobals082Log11K) = q11EdgeGlobals082Log11Down := by
  have hInt1 : (2 : Nat) ^ 3 = 8 := by decide +kernel
  have hBridge2 : (2 : Rat) ^ 3 = (8 : Rat) := by exact_mod_cast hInt1
  have hInt3 : 0 ≤ (3 : Int) := by decide +kernel
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : (pow2z q11EdgeGlobals082Log11K) = (8 : Rat) := by rw [show q11EdgeGlobals082Log11K = (3 : Int) by rfl, root129_pow2z_nonneg _ hInt3]; exact hBridge2
  have hBridge6 : (pow2z q11EdgeGlobals082Log11K) = N3.frac (8) (1) := hBridge5.trans hBridge4
  have hBridge7 : ((11 : Rat) / 2) = N3.frac (11) (2) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11 : Int) * 1 * (16 : Int) = (11 : Int) * 2 * (8 : Int) := by decide +kernel
  have hBridge13 : (((11 : Rat) / 2) / (pow2z q11EdgeGlobals082Log11K)) = N3.frac (11) (16) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge6).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : 0 < (16 : Nat) := by decide +kernel
  have hInt15 : (755914244096 : Int) * 16 ≤ (11 : Int) * 1099511627776 := by decide +kernel
  have hInt16 : (11 : Int) * 1099511627776 < ((755914244096 : Int) + 1) * 16 := by decide +kernel
  have hBridge17 : (rdn (((11 : Rat) / 2) / (pow2z q11EdgeGlobals082Log11K))) = N3.frac (755914244096) 1099511627776 := root129_rdn_cert (755914244096 : Int) hInt14 hBridge13 hInt15 hInt16
  have hBridge18 : q11EdgeGlobals082Log11Down = N3.frac (11) (16) := by simp only [q11EdgeGlobals082Log11Down, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (755914244096 : Int) * 16 = (11 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn (((11 : Rat) / 2) / (pow2z q11EdgeGlobals082Log11K))) = q11EdgeGlobals082Log11Down := by simpa only [hBridge17, hBridge18] using N3.eq hInt19 hInt20 hInt21
  exact hBridge22
theorem q11EdgeGlobals082Log11Up_exact : rup (((11 : Rat) / 2) / pow2z q11EdgeGlobals082Log11K) = q11EdgeGlobals082Log11Up := by
  have hInt1 : (2 : Nat) ^ 3 = 8 := by decide +kernel
  have hBridge2 : (2 : Rat) ^ 3 = (8 : Rat) := by exact_mod_cast hInt1
  have hInt3 : 0 ≤ (3 : Int) := by decide +kernel
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : (pow2z q11EdgeGlobals082Log11K) = (8 : Rat) := by rw [show q11EdgeGlobals082Log11K = (3 : Int) by rfl, root129_pow2z_nonneg _ hInt3]; exact hBridge2
  have hBridge6 : (pow2z q11EdgeGlobals082Log11K) = N3.frac (8) (1) := hBridge5.trans hBridge4
  have hBridge7 : ((11 : Rat) / 2) = N3.frac (11) (2) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11 : Int) * 1 * (16 : Int) = (11 : Int) * 2 * (8 : Int) := by decide +kernel
  have hBridge13 : (((11 : Rat) / 2) / (pow2z q11EdgeGlobals082Log11K)) = N3.frac (11) (16) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge6).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : 0 < (16 : Nat) := by decide +kernel
  have hInt15 : ((755914244096 : Int) - 1) * 16 < (11 : Int) * 1099511627776 := by decide +kernel
  have hInt16 : (11 : Int) * 1099511627776 ≤ (755914244096 : Int) * 16 := by decide +kernel
  have hBridge17 : (rup (((11 : Rat) / 2) / (pow2z q11EdgeGlobals082Log11K))) = N3.frac (755914244096) 1099511627776 := root129_rup_cert (755914244096 : Int) hInt14 hBridge13 hInt15 hInt16
  have hBridge18 : q11EdgeGlobals082Log11Up = N3.frac (11) (16) := by simp only [q11EdgeGlobals082Log11Up, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (755914244096 : Int) * 16 = (11 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rup (((11 : Rat) / 2) / (pow2z q11EdgeGlobals082Log11K))) = q11EdgeGlobals082Log11Up := by simpa only [hBridge17, hBridge18] using N3.eq hInt19 hInt20 hInt21
  exact hBridge22
theorem q11EdgeGlobals082Log11Y_exact : logCoordinate q11EdgeGlobals082Log11Down = q11EdgeGlobals082Log11Y := by
  have hBridge1 : q11EdgeGlobals082Log11Down = N3.frac (11) (16) := by simp only [q11EdgeGlobals082Log11Down, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11 : Int) * 1 - (1 : Int) * 16) * (16 : Int) = (-5 : Int) * 16 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082Log11Down - (1 : Rat)) = N3.frac (-5) (16) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hInt8 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt11 : ((11 : Int) * 1 + (1 : Int) * 16) * (16 : Int) = (27 : Int) * 16 * 1 := by decide +kernel
  have hBridge12 : (q11EdgeGlobals082Log11Down + (1 : Rat)) = N3.frac (27) (16) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt8 hInt9 hInt10 hInt11)
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (-5 : Int) * 16 * (27 : Int) = (-5 : Int) * 16 * (27 : Int) := by decide +kernel
  have hBridge18 : ((q11EdgeGlobals082Log11Down - (1 : Rat)) / (q11EdgeGlobals082Log11Down + (1 : Rat))) = N3.frac (-5) (27) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : logCoordinate q11EdgeGlobals082Log11Down = ((q11EdgeGlobals082Log11Down - (1 : Rat)) / (q11EdgeGlobals082Log11Down + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge20 : logCoordinate q11EdgeGlobals082Log11Down = N3.frac (-5) (27) := hBridge19.trans hBridge18
  have hBridge21 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (-5 : Int) * 27 = (-5 : Int) * 27 := by decide +kernel
  have hBridge25 : logCoordinate q11EdgeGlobals082Log11Down = q11EdgeGlobals082Log11Y := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
def q11EdgeGlobals082Log11H0 : Rat := ((16038665558845948 : Rat) / 15853617171287973)
def q11EdgeGlobals082Log11H1 : Rat := ((7401935502319 : Rat) / 21747074309037)
def q11EdgeGlobals082Log11H2 : Rat := ((30582146528 : Rat) / 149156888265)
def q11EdgeGlobals082Log11H3 : Rat := ((6006151 : Rat) / 40920957)
def q11EdgeGlobals082Log11H4 : Rat := ((916 : Rat) / 8019)
def q11EdgeGlobals082Log11H5 : Rat := ((1 : Rat) / 11)
def q11EdgeGlobals082Log11H6 : Rat := ((0 : Rat) / 1)
def q11EdgeGlobals082Log11P0 : Rat := ((1 : Rat) / 1)
def q11EdgeGlobals082Log11P1 : Rat := ((25 : Rat) / 729)
def q11EdgeGlobals082Log11P2 : Rat := ((625 : Rat) / 531441)
def q11EdgeGlobals082Log11P3 : Rat := ((15625 : Rat) / 387420489)
def q11EdgeGlobals082Log11P4 : Rat := ((390625 : Rat) / 282429536481)
def q11EdgeGlobals082Log11P5 : Rat := ((9765625 : Rat) / 205891132094649)
def q11EdgeGlobals082Log11P6 : Rat := ((244140625 : Rat) / 150094635296999121)
theorem q11EdgeGlobals082Log11H6_exact : hsum (q11EdgeGlobals082Log11Y ^ 2) 6 0 = q11EdgeGlobals082Log11H6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeGlobals082Log11H6 = N3.frac (0) (1) := by simp only [q11EdgeGlobals082Log11H6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeGlobals082Log11H6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (q11EdgeGlobals082Log11Y ^ 2) 6).trans hBridge6
theorem q11EdgeGlobals082Log11H5_exact : hsum (q11EdgeGlobals082Log11Y ^ 2) 5 1 = q11EdgeGlobals082Log11H5 := by
  have hBridge1 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082Log11H6 = N3.frac (0) (1) := by simp only [q11EdgeGlobals082Log11H6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 729 * 1 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge20 : ((1 / (11 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082Log11H5 = N3.frac (1) (11) := by simp only [q11EdgeGlobals082Log11H5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge25 : ((1 / (11 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H6)) = q11EdgeGlobals082Log11H5 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 5 0 q11EdgeGlobals082Log11H6 q11EdgeGlobals082Log11H5
    q11EdgeGlobals082Log11H6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082Log11H4_exact : hsum (q11EdgeGlobals082Log11Y ^ 2) 4 2 = q11EdgeGlobals082Log11H4 := by
  have hBridge1 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082Log11H5 = N3.frac (1) (11) := by simp only [q11EdgeGlobals082Log11H5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8019 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25 : Int) * (1 : Int) * (8019 : Int) = (25 : Int) * 729 * 11 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H5) = N3.frac (25) (8019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8019 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8019 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 8019 + (25 : Int) * 9) * (8019 : Int) = (916 : Int) * 9 * 8019 := by decide +kernel
  have hBridge20 : ((1 / (9 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H5)) = N3.frac (916) (8019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082Log11H4 = N3.frac (916) (8019) := by simp only [q11EdgeGlobals082Log11H4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (8019 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8019 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (916 : Int) * 8019 = (916 : Int) * 8019 := by decide +kernel
  have hBridge25 : ((1 / (9 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H5)) = q11EdgeGlobals082Log11H4 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 4 1 q11EdgeGlobals082Log11H5 q11EdgeGlobals082Log11H4
    q11EdgeGlobals082Log11H5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082Log11H3_exact : hsum (q11EdgeGlobals082Log11Y ^ 2) 3 3 = q11EdgeGlobals082Log11H3 := by
  have hBridge1 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082Log11H4 = N3.frac (916) (8019) := by simp only [q11EdgeGlobals082Log11H4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8019 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5845851 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25 : Int) * (916 : Int) * (5845851 : Int) = (22900 : Int) * 729 * 8019 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H4) = N3.frac (22900) (5845851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5845851 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40920957 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 5845851 + (22900 : Int) * 7) * (40920957 : Int) = (6006151 : Int) * 7 * 5845851 := by decide +kernel
  have hBridge20 : ((1 / (7 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H4)) = N3.frac (6006151) (40920957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082Log11H3 = N3.frac (6006151) (40920957) := by simp only [q11EdgeGlobals082Log11H3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (40920957 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (40920957 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6006151 : Int) * 40920957 = (6006151 : Int) * 40920957 := by decide +kernel
  have hBridge25 : ((1 / (7 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H4)) = q11EdgeGlobals082Log11H3 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 3 2 q11EdgeGlobals082Log11H4 q11EdgeGlobals082Log11H3
    q11EdgeGlobals082Log11H4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082Log11H2_exact : hsum (q11EdgeGlobals082Log11Y ^ 2) 2 4 = q11EdgeGlobals082Log11H2 := by
  have hBridge1 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082Log11H3 = N3.frac (6006151) (40920957) := by simp only [q11EdgeGlobals082Log11H3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40920957 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (29831377653 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25 : Int) * (6006151 : Int) * (29831377653 : Int) = (150153775 : Int) * 729 * 40920957 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H3) = N3.frac (150153775) (29831377653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29831377653 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (149156888265 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 29831377653 + (150153775 : Int) * 5) * (149156888265 : Int) = (30582146528 : Int) * 5 * 29831377653 := by decide +kernel
  have hBridge20 : ((1 / (5 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H3)) = N3.frac (30582146528) (149156888265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082Log11H2 = N3.frac (30582146528) (149156888265) := by simp only [q11EdgeGlobals082Log11H2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (149156888265 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (149156888265 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (30582146528 : Int) * 149156888265 = (30582146528 : Int) * 149156888265 := by decide +kernel
  have hBridge25 : ((1 / (5 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H3)) = q11EdgeGlobals082Log11H2 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 2 3 q11EdgeGlobals082Log11H3 q11EdgeGlobals082Log11H2
    q11EdgeGlobals082Log11H3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082Log11H1_exact : hsum (q11EdgeGlobals082Log11Y ^ 2) 1 5 = q11EdgeGlobals082Log11H1 := by
  have hBridge1 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082Log11H2 = N3.frac (30582146528) (149156888265) := by simp only [q11EdgeGlobals082Log11H2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (149156888265 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21747074309037 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25 : Int) * (30582146528 : Int) * (21747074309037 : Int) = (152910732640 : Int) * 729 * 149156888265 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H2) = N3.frac (152910732640) (21747074309037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21747074309037 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21747074309037 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 21747074309037 + (152910732640 : Int) * 3) * (21747074309037 : Int) = (7401935502319 : Int) * 3 * 21747074309037 := by decide +kernel
  have hBridge20 : ((1 / (3 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H2)) = N3.frac (7401935502319) (21747074309037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082Log11H1 = N3.frac (7401935502319) (21747074309037) := by simp only [q11EdgeGlobals082Log11H1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (21747074309037 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (21747074309037 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7401935502319 : Int) * 21747074309037 = (7401935502319 : Int) * 21747074309037 := by decide +kernel
  have hBridge25 : ((1 / (3 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H2)) = q11EdgeGlobals082Log11H1 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 1 4 q11EdgeGlobals082Log11H2 q11EdgeGlobals082Log11H1
    q11EdgeGlobals082Log11H2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082Log11H0_exact : hsum (q11EdgeGlobals082Log11Y ^ 2) 0 6 = q11EdgeGlobals082Log11H0 := by
  have hBridge1 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082Log11H1 = N3.frac (7401935502319) (21747074309037) := by simp only [q11EdgeGlobals082Log11H1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (21747074309037 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15853617171287973 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25 : Int) * (7401935502319 : Int) * (15853617171287973 : Int) = (185048387557975 : Int) * 729 * 21747074309037 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H1) = N3.frac (185048387557975) (15853617171287973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15853617171287973 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15853617171287973 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 15853617171287973 + (185048387557975 : Int) * 1) * (15853617171287973 : Int) = (16038665558845948 : Int) * 1 * 15853617171287973 := by decide +kernel
  have hBridge20 : ((1 / (1 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H1)) = N3.frac (16038665558845948) (15853617171287973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082Log11H0 = N3.frac (16038665558845948) (15853617171287973) := by simp only [q11EdgeGlobals082Log11H0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (15853617171287973 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (15853617171287973 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16038665558845948 : Int) * 15853617171287973 = (16038665558845948 : Int) * 15853617171287973 := by decide +kernel
  have hBridge25 : ((1 / (1 : Rat)) + ((q11EdgeGlobals082Log11Y ^ 2) * q11EdgeGlobals082Log11H1)) = q11EdgeGlobals082Log11H0 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 0 5 q11EdgeGlobals082Log11H1 q11EdgeGlobals082Log11H0
    q11EdgeGlobals082Log11H1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082Log11P0_exact : (q11EdgeGlobals082Log11Y ^ 2) ^ (0 : Nat) = q11EdgeGlobals082Log11P0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeGlobals082Log11P0 = N3.frac (1) (1) := by simp only [q11EdgeGlobals082Log11P0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeGlobals082Log11P0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
theorem q11EdgeGlobals082Log11P1_exact : (q11EdgeGlobals082Log11Y ^ 2) ^ (1 : Nat) = q11EdgeGlobals082Log11P1 := by
  have hBridge1 : q11EdgeGlobals082Log11P0 = N3.frac (1) (1) := by simp only [q11EdgeGlobals082Log11P0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge9 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * (25 : Int) * (729 : Int) = (25 : Int) * 1 * 729 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082Log11P0 * (q11EdgeGlobals082Log11Y ^ 2)) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082Log11P1 = N3.frac (25) (729) := by simp only [q11EdgeGlobals082Log11P1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25 : Int) * 729 = (25 : Int) * 729 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082Log11P0 * (q11EdgeGlobals082Log11Y ^ 2)) = q11EdgeGlobals082Log11P1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 0 q11EdgeGlobals082Log11P0 q11EdgeGlobals082Log11P1 q11EdgeGlobals082Log11P0_exact hBridge19
theorem q11EdgeGlobals082Log11P2_exact : (q11EdgeGlobals082Log11Y ^ 2) ^ (2 : Nat) = q11EdgeGlobals082Log11P2 := by
  have hBridge1 : q11EdgeGlobals082Log11P1 = N3.frac (25) (729) := by simp only [q11EdgeGlobals082Log11P1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge9 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge8.trans hBridge7
  have hInt10 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (531441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25 : Int) * (25 : Int) * (531441 : Int) = (625 : Int) * 729 * 729 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082Log11P1 * (q11EdgeGlobals082Log11Y ^ 2)) = N3.frac (625) (531441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082Log11P2 = N3.frac (625) (531441) := by simp only [q11EdgeGlobals082Log11P2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (531441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (531441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (625 : Int) * 531441 = (625 : Int) * 531441 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082Log11P1 * (q11EdgeGlobals082Log11Y ^ 2)) = q11EdgeGlobals082Log11P2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 1 q11EdgeGlobals082Log11P1 q11EdgeGlobals082Log11P2 q11EdgeGlobals082Log11P1_exact hBridge19
theorem q11EdgeGlobals082Log11P3_exact : (q11EdgeGlobals082Log11Y ^ 2) ^ (3 : Nat) = q11EdgeGlobals082Log11P3 := by
  have hBridge1 : q11EdgeGlobals082Log11P2 = N3.frac (625) (531441) := by simp only [q11EdgeGlobals082Log11P2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge9 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge8.trans hBridge7
  have hInt10 : (531441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (387420489 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (625 : Int) * (25 : Int) * (387420489 : Int) = (15625 : Int) * 531441 * 729 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082Log11P2 * (q11EdgeGlobals082Log11Y ^ 2)) = N3.frac (15625) (387420489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082Log11P3 = N3.frac (15625) (387420489) := by simp only [q11EdgeGlobals082Log11P3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (387420489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (387420489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15625 : Int) * 387420489 = (15625 : Int) * 387420489 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082Log11P2 * (q11EdgeGlobals082Log11Y ^ 2)) = q11EdgeGlobals082Log11P3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 2 q11EdgeGlobals082Log11P2 q11EdgeGlobals082Log11P3 q11EdgeGlobals082Log11P2_exact hBridge19
theorem q11EdgeGlobals082Log11P4_exact : (q11EdgeGlobals082Log11Y ^ 2) ^ (4 : Nat) = q11EdgeGlobals082Log11P4 := by
  have hBridge1 : q11EdgeGlobals082Log11P3 = N3.frac (15625) (387420489) := by simp only [q11EdgeGlobals082Log11P3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge9 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge8.trans hBridge7
  have hInt10 : (387420489 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (282429536481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15625 : Int) * (25 : Int) * (282429536481 : Int) = (390625 : Int) * 387420489 * 729 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082Log11P3 * (q11EdgeGlobals082Log11Y ^ 2)) = N3.frac (390625) (282429536481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082Log11P4 = N3.frac (390625) (282429536481) := by simp only [q11EdgeGlobals082Log11P4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (282429536481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (282429536481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (390625 : Int) * 282429536481 = (390625 : Int) * 282429536481 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082Log11P3 * (q11EdgeGlobals082Log11Y ^ 2)) = q11EdgeGlobals082Log11P4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 3 q11EdgeGlobals082Log11P3 q11EdgeGlobals082Log11P4 q11EdgeGlobals082Log11P3_exact hBridge19
theorem q11EdgeGlobals082Log11P5_exact : (q11EdgeGlobals082Log11Y ^ 2) ^ (5 : Nat) = q11EdgeGlobals082Log11P5 := by
  have hBridge1 : q11EdgeGlobals082Log11P4 = N3.frac (390625) (282429536481) := by simp only [q11EdgeGlobals082Log11P4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge9 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge8.trans hBridge7
  have hInt10 : (282429536481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (205891132094649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (390625 : Int) * (25 : Int) * (205891132094649 : Int) = (9765625 : Int) * 282429536481 * 729 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082Log11P4 * (q11EdgeGlobals082Log11Y ^ 2)) = N3.frac (9765625) (205891132094649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082Log11P5 = N3.frac (9765625) (205891132094649) := by simp only [q11EdgeGlobals082Log11P5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (205891132094649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (205891132094649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9765625 : Int) * 205891132094649 = (9765625 : Int) * 205891132094649 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082Log11P4 * (q11EdgeGlobals082Log11Y ^ 2)) = q11EdgeGlobals082Log11P5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 4 q11EdgeGlobals082Log11P4 q11EdgeGlobals082Log11P5 q11EdgeGlobals082Log11P4_exact hBridge19
theorem q11EdgeGlobals082Log11P6_exact : (q11EdgeGlobals082Log11Y ^ 2) ^ (6 : Nat) = q11EdgeGlobals082Log11P6 := by
  have hBridge1 : q11EdgeGlobals082Log11P5 = N3.frac (9765625) (205891132094649) := by simp only [q11EdgeGlobals082Log11P5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge9 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge8.trans hBridge7
  have hInt10 : (205891132094649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (150094635296999121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9765625 : Int) * (25 : Int) * (150094635296999121 : Int) = (244140625 : Int) * 205891132094649 * 729 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082Log11P5 * (q11EdgeGlobals082Log11Y ^ 2)) = N3.frac (244140625) (150094635296999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082Log11P6 = N3.frac (244140625) (150094635296999121) := by simp only [q11EdgeGlobals082Log11P6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (150094635296999121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (150094635296999121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (244140625 : Int) * 150094635296999121 = (244140625 : Int) * 150094635296999121 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082Log11P5 * (q11EdgeGlobals082Log11Y ^ 2)) = q11EdgeGlobals082Log11P6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082Log11Y ^ 2) 5 q11EdgeGlobals082Log11P5 q11EdgeGlobals082Log11P6 q11EdgeGlobals082Log11P5_exact hBridge19
def q11EdgeGlobals082Log11Positive : QI := ⟨((1874390349211 : Rat) / 1099511627776), ((234298793823 : Rat) / 137438953472)⟩
theorem q11EdgeGlobals082Log11Positive_exact : logPos ((11 : Rat) / 2) q11EdgeGlobals082Log11K = q11EdgeGlobals082Log11Positive := by
  refine q11LogPos082_exact ((11 : Rat) / 2) q11EdgeGlobals082Log11K q11EdgeGlobals082Log11Down q11EdgeGlobals082Log11Up q11EdgeGlobals082Log11Y q11EdgeGlobals082Log11H0 q11EdgeGlobals082Log11P6 q11EdgeGlobals082Log11Positive
    q11EdgeGlobals082Log11Down_exact q11EdgeGlobals082Log11Up_exact q11EdgeGlobals082Log11Y_exact q11EdgeGlobals082Log11H0_exact q11EdgeGlobals082Log11P6_exact ?_
  have hBridge1 : q11EdgeGlobals082Log11Positive.lo = N3.frac (1874390349211) (1099511627776) := by simp only [q11EdgeGlobals082Log11Positive, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeGlobals082Log11Positive.hi = N3.frac (234298793823) (137438953472) := by simp only [q11EdgeGlobals082Log11Positive, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11EdgeGlobals082Log11Down = N3.frac (11) (16) := by simp only [q11EdgeGlobals082Log11Down, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11EdgeGlobals082Log11Up = N3.frac (11) (16) := by simp only [q11EdgeGlobals082Log11Up, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11EdgeGlobals082Log11Y = N3.frac (-5) (27) := by simp only [q11EdgeGlobals082Log11Y, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeGlobals082Log11H0 = N3.frac (16038665558845948) (15853617171287973) := by simp only [q11EdgeGlobals082Log11H0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082Log11P6 = N3.frac (244140625) (150094635296999121) := by simp only [q11EdgeGlobals082Log11P6, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge10 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt11 : 0 < (1 : Int) := by decide +kernel
  have hInt12 : 0 < (16 : Int) := by decide +kernel
  have hInt13 : (0 : Int) * 16 < (11 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) < q11EdgeGlobals082Log11Down := by simpa only [hBridge8, hBridge3] using N3.lt hInt11 hInt12 hInt13
  have hInt15 : 0 < (27 : Int) := by decide +kernel
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : (-5 : Int) * 1 < (0 : Int) * 27 := by decide +kernel
  have hBridge18 : q11EdgeGlobals082Log11Y < (0 : Rat) := by simpa only [hBridge5, hBridge8] using N3.lt hInt15 hInt16 hInt17
  have hBridge19 : (-q11EdgeGlobals082Log11Y) = N3.frac (5) (27) := (congrArg (fun a : Rat => -a) hBridge5).trans (N3.neg (-5) (27))
  have hInt20 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15853617171287973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (428047663624775271 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5 : Int) * (16038665558845948 : Int) * (428047663624775271 : Int) = (-80193327794229740 : Int) * 27 * 15853617171287973 := by decide +kernel
  have hBridge24 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0) = N3.frac (-80193327794229740) (428047663624775271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge6).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (428047663624775271 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (428047663624775271 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2 : Int) * (-80193327794229740 : Int) * (428047663624775271 : Int) = (-160386655588459480 : Int) * 1 * 428047663624775271 := by decide +kernel
  have hBridge29 : ((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) = N3.frac (-160386655588459480) (428047663624775271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge10 hBridge24).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (150094635296999121 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (4052555153018976267 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (5 : Int) * (244140625 : Int) * (4052555153018976267 : Int) = (1220703125 : Int) * 27 * 150094635296999121 := by decide +kernel
  have hBridge34 : ((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) = N3.frac (1220703125) (4052555153018976267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge19 hBridge7).trans (N3.mul hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (27 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (-5 : Int) * (-5 : Int) * (729 : Int) = (25 : Int) * 27 * 27 := by decide +kernel
  have hBridge39 : (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) = N3.frac (25) (729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge5).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hBridge40 : (q11EdgeGlobals082Log11Y ^ 2) = (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11Y) := pow_two q11EdgeGlobals082Log11Y
  have hBridge41 : (q11EdgeGlobals082Log11Y ^ 2) = N3.frac (25) (729) := hBridge40.trans hBridge39
  have hInt42 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt45 : ((1 : Int) * 729 - (25 : Int) * 1) * (729 : Int) = (704 : Int) * 1 * 729 := by decide +kernel
  have hBridge46 : ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2)) = N3.frac (704) (729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge9 hBridge41).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
  have hInt47 : (4052555153018976267 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (729 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3913578638855088192 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (704 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1220703125 : Int) * 729 * (3913578638855088192 : Int) = (1220703125 : Int) * 4052555153018976267 * (704 : Int) := by decide +kernel
  have hBridge52 : (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))) = N3.frac (1220703125) (3913578638855088192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge34 hBridge46).trans (N3.div hInt47 hInt50 hInt48 hInt49 hInt51)
  have hInt53 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3913578638855088192 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1956789319427544096 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (2 : Int) * (1220703125 : Int) * (1956789319427544096 : Int) = (1220703125 : Int) * 1 * 3913578638855088192 := by decide +kernel
  have hBridge57 : ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2)))) = N3.frac (1220703125) (1956789319427544096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge10 hBridge52).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((11 : Int) * 16 - (11 : Int) * 16) * (1 : Int) = (0 : Int) * 16 * 16 := by decide +kernel
  have hBridge62 : (q11EdgeGlobals082Log11Up - q11EdgeGlobals082Log11Down) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge4 hBridge3).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (0 : Int) * 16 * (1 : Int) = (0 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge68 : ((q11EdgeGlobals082Log11Up - q11EdgeGlobals082Log11Down) / q11EdgeGlobals082Log11Down) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge62 hBridge3).trans (N3.div hInt63 hInt66 hInt64 hInt65 hInt67)
  have hInt69 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
  have hBridge70 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
  have hBridge71 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt69
  have hBridge72 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge71.trans hBridge70
  have hBridge73 : (693147180559945309417 : Rat) = N3.frac (693147180559945309417) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (693147180559945309417 : Int)
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (693147180559945309417 : Int) * 1 * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
  have hBridge79 : ((693147180559945309417 : Rat) / ((10 : Rat)^21)) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge73 hBridge72).trans (N3.div hInt74 hInt77 hInt75 hInt76 hInt78)
  have hBridge80 : (693147180559945309418 : Rat) = N3.frac (693147180559945309418) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (693147180559945309418 : Int)
  have hInt81 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (693147180559945309418 : Int) * 1 * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
  have hBridge86 : ((693147180559945309418 : Rat) / ((10 : Rat)^21)) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge80 hBridge72).trans (N3.div hInt81 hInt84 hInt82 hInt83 hInt85)
  have hBridge87 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge88 : (q11EdgeGlobals082Log11K : Rat) = (3 : Rat) := by simp only [q11EdgeGlobals082Log11K, Int.cast_ofNat, Int.cast_neg]
  have hBridge89 : (q11EdgeGlobals082Log11K : Rat) = N3.frac (3) (1) := hBridge88.trans hBridge87
  have hInt90 : 0 < (1 : Int) := by decide +kernel
  have hInt91 : 0 < (1 : Int) := by decide +kernel
  have hInt92 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge93 : (0 : Rat) ≤ (q11EdgeGlobals082Log11K : Rat) := by simpa only [hBridge8, hBridge89] using N3.le hInt90 hInt91 hInt92
  have hInt94 : (428047663624775271 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1956789319427544096 : Int) ≠ 0 := by decide +kernel
  have hInt96 : (13697525235992808672 : Int) ≠ 0 := by decide +kernel
  have hInt97 : ((-160386655588459480 : Int) * 1956789319427544096 - (1220703125 : Int) * 428047663624775271) * (13697525235992808672 : Int) = (-5132372987375625235 : Int) * 428047663624775271 * 1956789319427544096 := by decide +kernel
  have hBridge98 : (((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) - ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) = N3.frac (-5132372987375625235) (13697525235992808672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge57).trans (N3.sub hInt94 hInt95 hInt96 hInt97)
  have hInt99 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge103 : ((q11EdgeGlobals082Log11K : Rat) * ((693147180559945309417 : Rat) / ((10 : Rat)^21))) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge89 hBridge79).trans (N3.mul hInt99 hInt100 hInt101 hInt102)
  have hInt104 : (13697525235992808672 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (428047663624775271000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt107 : ((-5132372987375625235 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 13697525235992808672) * (428047663624775271000000000000000000000 : Int) = (729713437704866227449203514721555081021 : Int) * 13697525235992808672 * 1000000000000000000000 := by decide +kernel
  have hBridge108 : ((((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) - ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) + ((q11EdgeGlobals082Log11K : Rat) * ((693147180559945309417 : Rat) / ((10 : Rat)^21)))) = N3.frac (729713437704866227449203514721555081021) (428047663624775271000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge98 hBridge103).trans (N3.add hInt104 hInt105 hInt106 hInt107)
  have hInt109 : (428047663624775271 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1956789319427544096 : Int) ≠ 0 := by decide +kernel
  have hInt111 : (4565841745330936224 : Int) ≠ 0 := by decide +kernel
  have hInt112 : ((-160386655588459480 : Int) * 1956789319427544096 + (1220703125 : Int) * 428047663624775271) * (4565841745330936224 : Int) = (-1710790990095260495 : Int) * 428047663624775271 * 1956789319427544096 := by decide +kernel
  have hBridge113 : (((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) + ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) = N3.frac (-1710790990095260495) (4565841745330936224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge29 hBridge57).trans (N3.add hInt109 hInt110 hInt111 hInt112)
  have hInt114 : (4565841745330936224 : Int) ≠ 0 := by decide +kernel
  have hInt115 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt116 : (4565841745330936224 : Int) ≠ 0 := by decide +kernel
  have hInt117 : ((-1710790990095260495 : Int) * 1 + (0 : Int) * 4565841745330936224) * (4565841745330936224 : Int) = (-1710790990095260495 : Int) * 4565841745330936224 * 1 := by decide +kernel
  have hBridge118 : ((((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) + ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) + ((q11EdgeGlobals082Log11Up - q11EdgeGlobals082Log11Down) / q11EdgeGlobals082Log11Down)) = N3.frac (-1710790990095260495) (4565841745330936224) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge113 hBridge68).trans (N3.add hInt114 hInt115 hInt116 hInt117)
  have hInt119 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt120 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt121 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt122 : (3 : Int) * (346573590279972654709 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 500000000000000000000 := by decide +kernel
  have hBridge123 : ((q11EdgeGlobals082Log11K : Rat) * ((693147180559945309418 : Rat) / ((10 : Rat)^21))) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge89 hBridge86).trans (N3.mul hInt119 hInt120 hInt121 hInt122)
  have hInt124 : (4565841745330936224 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt126 : (71341277270795878500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt127 : ((-1710790990095260495 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4565841745330936224) * (71341277270795878500000000000000000000 : Int) = (121618906373153974106331276285404901139 : Int) * 4565841745330936224 * 500000000000000000000 := by decide +kernel
  have hBridge128 : (((((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) + ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) + ((q11EdgeGlobals082Log11Up - q11EdgeGlobals082Log11Down) / q11EdgeGlobals082Log11Down)) + ((q11EdgeGlobals082Log11K : Rat) * ((693147180559945309418 : Rat) / ((10 : Rat)^21)))) = N3.frac (121618906373153974106331276285404901139) (71341277270795878500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge118 hBridge123).trans (N3.add hInt124 hInt125 hInt126 hInt127)
  have hInt129 : 0 < (428047663624775271000000000000000000000 : Nat) := by decide +kernel
  have hInt130 : (1874390349211 : Int) * 428047663624775271000000000000000000000 ≤ (729713437704866227449203514721555081021 : Int) * 1099511627776 := by decide +kernel
  have hInt131 : (729713437704866227449203514721555081021 : Int) * 1099511627776 < ((1874390349211 : Int) + 1) * 428047663624775271000000000000000000000 := by decide +kernel
  have hBridge132 : (rdn ((((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) - ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) + ((q11EdgeGlobals082Log11K : Rat) * ((693147180559945309417 : Rat) / ((10 : Rat)^21))))) = N3.frac (1874390349211) 1099511627776 := root129_rdn_cert (1874390349211 : Int) hInt129 hBridge108 hInt130 hInt131
  have hInt133 : 0 < (71341277270795878500000000000000000000 : Nat) := by decide +kernel
  have hInt134 : ((1874390350584 : Int) - 1) * 71341277270795878500000000000000000000 < (121618906373153974106331276285404901139 : Int) * 1099511627776 := by decide +kernel
  have hInt135 : (121618906373153974106331276285404901139 : Int) * 1099511627776 ≤ (1874390350584 : Int) * 71341277270795878500000000000000000000 := by decide +kernel
  have hBridge136 : (rup (((((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) + ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) + ((q11EdgeGlobals082Log11Up - q11EdgeGlobals082Log11Down) / q11EdgeGlobals082Log11Down)) + ((q11EdgeGlobals082Log11K : Rat) * ((693147180559945309418 : Rat) / ((10 : Rat)^21))))) = N3.frac (1874390350584) 1099511627776 := root129_rup_cert (1874390350584 : Int) hInt133 hBridge128 hInt134 hInt135
  have hInt137 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt138 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt139 : (1874390349211 : Int) * 1099511627776 = (1874390349211 : Int) * 1099511627776 := by decide +kernel
  have hBridge140 : (rdn ((((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) - ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) + ((q11EdgeGlobals082Log11K : Rat) * ((693147180559945309417 : Rat) / ((10 : Rat)^21))))) = q11EdgeGlobals082Log11Positive.lo := by simpa only [hBridge132, hBridge1] using N3.eq hInt137 hInt138 hInt139
  have hInt141 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt143 : (1874390350584 : Int) * 137438953472 = (234298793823 : Int) * 1099511627776 := by decide +kernel
  have hBridge144 : (rup (((((2 : Rat) * (q11EdgeGlobals082Log11Y * q11EdgeGlobals082Log11H0)) + ((2 : Rat) * (((-q11EdgeGlobals082Log11Y) * q11EdgeGlobals082Log11P6) / ((1 : Rat) - (q11EdgeGlobals082Log11Y ^ 2))))) + ((q11EdgeGlobals082Log11Up - q11EdgeGlobals082Log11Down) / q11EdgeGlobals082Log11Down)) + ((q11EdgeGlobals082Log11K : Rat) * ((693147180559945309418 : Rat) / ((10 : Rat)^21))))) = q11EdgeGlobals082Log11Positive.hi := by simpa only [hBridge136, hBridge2] using N3.eq hInt141 hInt142 hInt143
  simp only [q11QIFields082, q11LogPosFinish082, if_neg (not_le_of_gt hBridge14), abs_of_neg hBridge18, rnd, add, smul, if_pos hBridge93, L2]
  exact ⟨hBridge140, hBridge144⟩
def q11EdgeGlobals082Log11Value : QI := ⟨((1874390349211 : Rat) / 1099511627776), ((234298793823 : Rat) / 137438953472)⟩
theorem q11EdgeGlobals082Log11Value_exact : logI ((11 : Rat) / 2) = q11EdgeGlobals082Log11Value := by
  refine q11LogI082_exact ((11 : Rat) / 2) q11EdgeGlobals082Log11K q11EdgeGlobals082Log11Positive q11EdgeGlobals082Log11Value q11EdgeGlobals082Log11K_exact q11EdgeGlobals082Log11Positive_exact ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeGlobals082Log11Value.lo = N3.frac (1874390349211) (1099511627776) := by simp only [q11EdgeGlobals082Log11Value, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11EdgeGlobals082Log11Value.hi = N3.frac (234298793823) (137438953472) := by simp only [q11EdgeGlobals082Log11Value, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : ((11 : Rat) / 2) = N3.frac (11) (2) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2 < (11 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < ((11 : Rat) / 2) := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeGlobals082Log11Positive.lo = N3.frac (1874390349211) (1099511627776) := by simp only [q11EdgeGlobals082Log11Positive, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11EdgeGlobals082Log11Positive.hi = N3.frac (234298793823) (137438953472) := by simp only [q11EdgeGlobals082Log11Positive, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1874390349211 : Int) * 1099511627776 = (1874390349211 : Int) * 1099511627776 := by decide +kernel
  have hBridge14 : q11EdgeGlobals082Log11Positive.lo = q11EdgeGlobals082Log11Value.lo := by simpa only [hBridge9, hBridge2] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (234298793823 : Int) * 137438953472 = (234298793823 : Int) * 137438953472 := by decide +kernel
  have hBridge18 : q11EdgeGlobals082Log11Positive.hi = q11EdgeGlobals082Log11Value.hi := by simpa only [hBridge10, hBridge3] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
def q11EdgeGlobals082LogScaleK : Int := 0
def q11EdgeGlobals082LogScaleDown : Rat := ((666111631897 : Rat) / 549755813888)
def q11EdgeGlobals082LogScaleUp : Rat := ((1332223263795 : Rat) / 1099511627776)
def q11EdgeGlobals082LogScaleY : Rat := ((116355818009 : Rat) / 1215867445785)
theorem q11EdgeGlobals082LogScaleK_exact : logRed ((24233 : Rat) / 20000) = q11EdgeGlobals082LogScaleK := by
  have hBridge1 : ((24233 : Rat) / 20000) = N3.frac (24233) (20000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-8103 : Int) * 24233 + (9818 : Int) * 20000 = 1 := by decide +kernel
  have hBridge4 : ((24233 : Rat) / 20000).num = (24233 : Int) ∧ ((24233 : Rat) / 20000).den = (20000 : Nat) := N3.canonical hInt2 (-8103) (9818) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 14 ≤ 24233 := by decide +kernel
  have hInt6 : (24233 : Nat) < 2 ^ (14 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 24233 = 14 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 14 ≤ 20000 := by decide +kernel
  have hInt9 : (20000 : Nat) < 2 ^ (14 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 20000 = 14 := N3.log2 hInt8 hInt9
  have hInt11 : (14 : Int) - 14 = 0 := by decide +kernel
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge14
  have hInt17 : (20000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (24233 : Int) * 1 * (20000 : Int) = (24233 : Int) * 20000 * (1 : Int) := by decide +kernel
  have hBridge22 : (((24233 : Rat) / 20000) / pow2z (0 : Int)) = N3.frac (24233) (20000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (20000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (24233 : Int) * 3 ≤ (4 : Int) * 20000 := by decide +kernel
  have hBridge42 : (((24233 : Rat) / 20000) / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (20000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 20000 ≤ (24233 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (((24233 : Rat) / 20000) / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.le hInt43 hInt44 hInt45
  have he : (Nat.log2 ((24233 : Rat) / 20000).num.natAbs : Int) - (Nat.log2 ((24233 : Rat) / 20000).den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24233 : Int) - (Nat.log2 20000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt11
  simpa only [q11EdgeGlobals082LogScaleK] using (root129_logRed_middle ((24233 : Rat) / 20000) 0 he hBridge42 hBridge46)
theorem q11EdgeGlobals082LogScaleDown_exact : rdn (((24233 : Rat) / 20000) / pow2z q11EdgeGlobals082LogScaleK) = q11EdgeGlobals082LogScaleDown := by
  have hInt1 : (2 : Nat) ^ 0 = 1 := by decide +kernel
  have hBridge2 : (2 : Rat) ^ 0 = (1 : Rat) := by exact_mod_cast hInt1
  have hInt3 : 0 ≤ (0 : Int) := by decide +kernel
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (pow2z q11EdgeGlobals082LogScaleK) = (1 : Rat) := by rw [show q11EdgeGlobals082LogScaleK = (0 : Int) by rfl, root129_pow2z_nonneg _ hInt3]; exact hBridge2
  have hBridge6 : (pow2z q11EdgeGlobals082LogScaleK) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : ((24233 : Rat) / 20000) = N3.frac (24233) (20000) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (20000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (20000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24233 : Int) * 1 * (20000 : Int) = (24233 : Int) * 20000 * (1 : Int) := by decide +kernel
  have hBridge13 : (((24233 : Rat) / 20000) / (pow2z q11EdgeGlobals082LogScaleK)) = N3.frac (24233) (20000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge6).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : 0 < (20000 : Nat) := by decide +kernel
  have hInt15 : (1332223263794 : Int) * 20000 ≤ (24233 : Int) * 1099511627776 := by decide +kernel
  have hInt16 : (24233 : Int) * 1099511627776 < ((1332223263794 : Int) + 1) * 20000 := by decide +kernel
  have hBridge17 : (rdn (((24233 : Rat) / 20000) / (pow2z q11EdgeGlobals082LogScaleK))) = N3.frac (1332223263794) 1099511627776 := root129_rdn_cert (1332223263794 : Int) hInt14 hBridge13 hInt15 hInt16
  have hBridge18 : q11EdgeGlobals082LogScaleDown = N3.frac (666111631897) (549755813888) := by simp only [q11EdgeGlobals082LogScaleDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1332223263794 : Int) * 549755813888 = (666111631897 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn (((24233 : Rat) / 20000) / (pow2z q11EdgeGlobals082LogScaleK))) = q11EdgeGlobals082LogScaleDown := by simpa only [hBridge17, hBridge18] using N3.eq hInt19 hInt20 hInt21
  exact hBridge22
theorem q11EdgeGlobals082LogScaleUp_exact : rup (((24233 : Rat) / 20000) / pow2z q11EdgeGlobals082LogScaleK) = q11EdgeGlobals082LogScaleUp := by
  have hInt1 : (2 : Nat) ^ 0 = 1 := by decide +kernel
  have hBridge2 : (2 : Rat) ^ 0 = (1 : Rat) := by exact_mod_cast hInt1
  have hInt3 : 0 ≤ (0 : Int) := by decide +kernel
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge5 : (pow2z q11EdgeGlobals082LogScaleK) = (1 : Rat) := by rw [show q11EdgeGlobals082LogScaleK = (0 : Int) by rfl, root129_pow2z_nonneg _ hInt3]; exact hBridge2
  have hBridge6 : (pow2z q11EdgeGlobals082LogScaleK) = N3.frac (1) (1) := hBridge5.trans hBridge4
  have hBridge7 : ((24233 : Rat) / 20000) = N3.frac (24233) (20000) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (20000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (20000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24233 : Int) * 1 * (20000 : Int) = (24233 : Int) * 20000 * (1 : Int) := by decide +kernel
  have hBridge13 : (((24233 : Rat) / 20000) / (pow2z q11EdgeGlobals082LogScaleK)) = N3.frac (24233) (20000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge6).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : 0 < (20000 : Nat) := by decide +kernel
  have hInt15 : ((1332223263795 : Int) - 1) * 20000 < (24233 : Int) * 1099511627776 := by decide +kernel
  have hInt16 : (24233 : Int) * 1099511627776 ≤ (1332223263795 : Int) * 20000 := by decide +kernel
  have hBridge17 : (rup (((24233 : Rat) / 20000) / (pow2z q11EdgeGlobals082LogScaleK))) = N3.frac (1332223263795) 1099511627776 := root129_rup_cert (1332223263795 : Int) hInt14 hBridge13 hInt15 hInt16
  have hBridge18 : q11EdgeGlobals082LogScaleUp = N3.frac (1332223263795) (1099511627776) := by simp only [q11EdgeGlobals082LogScaleUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1332223263795 : Int) * 1099511627776 = (1332223263795 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rup (((24233 : Rat) / 20000) / (pow2z q11EdgeGlobals082LogScaleK))) = q11EdgeGlobals082LogScaleUp := by simpa only [hBridge17, hBridge18] using N3.eq hInt19 hInt20 hInt21
  exact hBridge22
theorem q11EdgeGlobals082LogScaleY_exact : logCoordinate q11EdgeGlobals082LogScaleDown = q11EdgeGlobals082LogScaleY := by
  have hBridge1 : q11EdgeGlobals082LogScaleDown = N3.frac (666111631897) (549755813888) := by simp only [q11EdgeGlobals082LogScaleDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((666111631897 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (116355818009 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082LogScaleDown - (1 : Rat)) = N3.frac (116355818009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : ((666111631897 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1215867445785 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge12 : (q11EdgeGlobals082LogScaleDown + (1 : Rat)) = N3.frac (1215867445785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt8 hInt9 hInt10 hInt11)
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (116355818009 : Int) * 549755813888 * (1215867445785 : Int) = (116355818009 : Int) * 549755813888 * (1215867445785 : Int) := by decide +kernel
  have hBridge18 : ((q11EdgeGlobals082LogScaleDown - (1 : Rat)) / (q11EdgeGlobals082LogScaleDown + (1 : Rat))) = N3.frac (116355818009) (1215867445785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : logCoordinate q11EdgeGlobals082LogScaleDown = ((q11EdgeGlobals082LogScaleDown - (1 : Rat)) / (q11EdgeGlobals082LogScaleDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge20 : logCoordinate q11EdgeGlobals082LogScaleDown = N3.frac (116355818009) (1215867445785) := hBridge19.trans hBridge18
  have hBridge21 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (116355818009 : Int) * 1215867445785 = (116355818009 : Int) * 1215867445785 := by decide +kernel
  have hBridge25 : logCoordinate q11EdgeGlobals082LogScaleDown = q11EdgeGlobals082LogScaleY := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
def q11EdgeGlobals082LogScaleH0 : Rat := ((545361013469525827895156599211276022830243529827474354458250093574409954802582183154911547525415106231056431680618155936732 : Rat) / 543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125)
def q11EdgeGlobals082LogScaleH1 : Rat := ((123269262454227669404172638599375906405437650097204624432553863532899392376998337296270650630152847 : Rat) / 367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125)
def q11EdgeGlobals082LogScaleH2 : Rat := ((50082965229488496306609270045597917314702395103646617366971842934468044512 : Rat) / 248775787016447138269102699522621737251722471636853131855700805630430828125)
def q11EdgeGlobals082LogScaleH3 : Rat := ((24212693832708155985366846876691036709862670512727 : Rat) / 168281218341160346524901056217051624322573532798125)
def q11EdgeGlobals082LogScaleH4 : Rat := ((1820390910042003423938356 : Rat) / 16261670102917139056928475)
def q11EdgeGlobals082LogScaleH5 : Rat := ((1 : Rat) / 11)
def q11EdgeGlobals082LogScaleH6 : Rat := ((0 : Rat) / 1)
def q11EdgeGlobals082LogScaleP0 : Rat := ((1 : Rat) / 1)
def q11EdgeGlobals082LogScaleP1 : Rat := ((13538676384543528724081 : Rat) / 1478333645719739914266225)
def q11EdgeGlobals082LogScaleP2 : Rat := ((183295758245396634457777597080109119829294561 : Rat) / 2185470368067017487336377353468202913280175750625)
def q11EdgeGlobals082LogScaleP3 : Rat := ((2481581953543951201255174066731348113383714205435415833266643023441 : Rat) / 3230854376836975821676658435358723860411980151127962751372737735460140625)
def q11EdgeGlobals082LogScaleP4 : Rat := ((33597334990754888307394035507638494781341095433606285480711847759324109034132986904182721 : Rat) / 4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625)
def q11EdgeGlobals082LogScaleP5 : Rat := ((454863445822931181279920301482454286743026292793557359878754460563997777130502671469304303273664780547216804401 : Rat) / 7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625)
def q11EdgeGlobals082LogScaleP6 : Rat := ((6158248992155013177990904733095209236257501578217050409586599875524442378675068947718643070090612143042204436211501584655757675480481 : Rat) / 10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625)
theorem q11EdgeGlobals082LogScaleH6_exact : hsum (q11EdgeGlobals082LogScaleY ^ 2) 6 0 = q11EdgeGlobals082LogScaleH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeGlobals082LogScaleH6 = N3.frac (0) (1) := by simp only [q11EdgeGlobals082LogScaleH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeGlobals082LogScaleH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (q11EdgeGlobals082LogScaleY ^ 2) 6).trans hBridge6
theorem q11EdgeGlobals082LogScaleH5_exact : hsum (q11EdgeGlobals082LogScaleY ^ 2) 5 1 = q11EdgeGlobals082LogScaleH5 := by
  have hBridge1 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082LogScaleH6 = N3.frac (0) (1) := by simp only [q11EdgeGlobals082LogScaleH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13538676384543528724081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1478333645719739914266225 * 1 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge20 : ((1 / (11 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082LogScaleH5 = N3.frac (1) (11) := by simp only [q11EdgeGlobals082LogScaleH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge25 : ((1 / (11 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH6)) = q11EdgeGlobals082LogScaleH5 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 5 0 q11EdgeGlobals082LogScaleH6 q11EdgeGlobals082LogScaleH5
    q11EdgeGlobals082LogScaleH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082LogScaleH4_exact : hsum (q11EdgeGlobals082LogScaleY ^ 2) 4 2 = q11EdgeGlobals082LogScaleH4 := by
  have hBridge1 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082LogScaleH5 = N3.frac (1) (11) := by simp only [q11EdgeGlobals082LogScaleH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16261670102917139056928475 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13538676384543528724081 : Int) * (1 : Int) * (16261670102917139056928475 : Int) = (13538676384543528724081 : Int) * 1478333645719739914266225 * 11 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH5) = N3.frac (13538676384543528724081) (16261670102917139056928475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16261670102917139056928475 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16261670102917139056928475 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 16261670102917139056928475 + (13538676384543528724081 : Int) * 9) * (16261670102917139056928475 : Int) = (1820390910042003423938356 : Int) * 9 * 16261670102917139056928475 := by decide +kernel
  have hBridge20 : ((1 / (9 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH5)) = N3.frac (1820390910042003423938356) (16261670102917139056928475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082LogScaleH4 = N3.frac (1820390910042003423938356) (16261670102917139056928475) := by simp only [q11EdgeGlobals082LogScaleH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (16261670102917139056928475 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (16261670102917139056928475 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1820390910042003423938356 : Int) * 16261670102917139056928475 = (1820390910042003423938356 : Int) * 16261670102917139056928475 := by decide +kernel
  have hBridge25 : ((1 / (9 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH5)) = q11EdgeGlobals082LogScaleH4 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 4 1 q11EdgeGlobals082LogScaleH5 q11EdgeGlobals082LogScaleH4
    q11EdgeGlobals082LogScaleH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082LogScaleH3_exact : hsum (q11EdgeGlobals082LogScaleY ^ 2) 3 3 = q11EdgeGlobals082LogScaleH3 := by
  have hBridge1 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082LogScaleH4 = N3.frac (1820390910042003423938356) (16261670102917139056928475) := by simp only [q11EdgeGlobals082LogScaleH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16261670102917139056928475 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24040174048737192360700150888150232046081933256875 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13538676384543528724081 : Int) * (1820390910042003423938356 : Int) * (24040174048737192360700150888150232046081933256875 : Int) = (24645683424423374952385141220114951968676750836 : Int) * 1478333645719739914266225 * 16261670102917139056928475 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH4) = N3.frac (24645683424423374952385141220114951968676750836) (24040174048737192360700150888150232046081933256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24040174048737192360700150888150232046081933256875 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (168281218341160346524901056217051624322573532798125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 24040174048737192360700150888150232046081933256875 + (24645683424423374952385141220114951968676750836 : Int) * 7) * (168281218341160346524901056217051624322573532798125 : Int) = (24212693832708155985366846876691036709862670512727 : Int) * 7 * 24040174048737192360700150888150232046081933256875 := by decide +kernel
  have hBridge20 : ((1 / (7 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH4)) = N3.frac (24212693832708155985366846876691036709862670512727) (168281218341160346524901056217051624322573532798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082LogScaleH3 = N3.frac (24212693832708155985366846876691036709862670512727) (168281218341160346524901056217051624322573532798125) := by simp only [q11EdgeGlobals082LogScaleH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (168281218341160346524901056217051624322573532798125 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (168281218341160346524901056217051624322573532798125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24212693832708155985366846876691036709862670512727 : Int) * 168281218341160346524901056217051624322573532798125 = (24212693832708155985366846876691036709862670512727 : Int) * 168281218341160346524901056217051624322573532798125 := by decide +kernel
  have hBridge25 : ((1 / (7 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH4)) = q11EdgeGlobals082LogScaleH3 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 3 2 q11EdgeGlobals082LogScaleH4 q11EdgeGlobals082LogScaleH3
    q11EdgeGlobals082LogScaleH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082LogScaleH2_exact : hsum (q11EdgeGlobals082LogScaleY ^ 2) 2 4 = q11EdgeGlobals082LogScaleH2 := by
  have hBridge1 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082LogScaleH3 = N3.frac (24212693832708155985366846876691036709862670512727) (168281218341160346524901056217051624322573532798125) := by simp only [q11EdgeGlobals082LogScaleH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (168281218341160346524901056217051624322573532798125 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (248775787016447138269102699522621737251722471636853131855700805630430828125 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13538676384543528724081 : Int) * (24212693832708155985366846876691036709862670512727 : Int) * (248775787016447138269102699522621737251722471636853131855700805630430828125 : Int) = (327807826199068652788730141073569864357900776275990995831681808381878887 : Int) * 1478333645719739914266225 * 168281218341160346524901056217051624322573532798125 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH3) = N3.frac (327807826199068652788730141073569864357900776275990995831681808381878887) (248775787016447138269102699522621737251722471636853131855700805630430828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (248775787016447138269102699522621737251722471636853131855700805630430828125 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (248775787016447138269102699522621737251722471636853131855700805630430828125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 248775787016447138269102699522621737251722471636853131855700805630430828125 + (327807826199068652788730141073569864357900776275990995831681808381878887 : Int) * 5) * (248775787016447138269102699522621737251722471636853131855700805630430828125 : Int) = (50082965229488496306609270045597917314702395103646617366971842934468044512 : Int) * 5 * 248775787016447138269102699522621737251722471636853131855700805630430828125 := by decide +kernel
  have hBridge20 : ((1 / (5 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH3)) = N3.frac (50082965229488496306609270045597917314702395103646617366971842934468044512) (248775787016447138269102699522621737251722471636853131855700805630430828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082LogScaleH2 = N3.frac (50082965229488496306609270045597917314702395103646617366971842934468044512) (248775787016447138269102699522621737251722471636853131855700805630430828125) := by simp only [q11EdgeGlobals082LogScaleH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (248775787016447138269102699522621737251722471636853131855700805630430828125 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (248775787016447138269102699522621737251722471636853131855700805630430828125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (50082965229488496306609270045597917314702395103646617366971842934468044512 : Int) * 248775787016447138269102699522621737251722471636853131855700805630430828125 = (50082965229488496306609270045597917314702395103646617366971842934468044512 : Int) * 248775787016447138269102699522621737251722471636853131855700805630430828125 := by decide +kernel
  have hBridge25 : ((1 / (5 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH3)) = q11EdgeGlobals082LogScaleH2 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 2 3 q11EdgeGlobals082LogScaleH3 q11EdgeGlobals082LogScaleH2
    q11EdgeGlobals082LogScaleH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082LogScaleH1_exact : hsum (q11EdgeGlobals082LogScaleY ^ 2) 1 5 = q11EdgeGlobals082LogScaleH1 := by
  have hBridge1 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082LogScaleH2 = N3.frac (50082965229488496306609270045597917314702395103646617366971842934468044512) (248775787016447138269102699522621737251722471636853131855700805630430828125) := by simp only [q11EdgeGlobals082LogScaleH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (248775787016447138269102699522621737251722471636853131855700805630430828125 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13538676384543528724081 : Int) * (50082965229488496306609270045597917314702395103646617366971842934468044512 : Int) * (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 : Int) = (678057058620390575535339117235613743823436621266788821380625739217621595378099755738074474293472 : Int) * 1478333645719739914266225 * 248775787016447138269102699522621737251722471636853131855700805630430828125 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH2) = N3.frac (678057058620390575535339117235613743823436621266788821380625739217621595378099755738074474293472) (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 + (678057058620390575535339117235613743823436621266788821380625739217621595378099755738074474293472 : Int) * 3) * (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 : Int) = (123269262454227669404172638599375906405437650097204624432553863532899392376998337296270650630152847 : Int) * 3 * 367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 := by decide +kernel
  have hBridge20 : ((1 / (3 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH2)) = N3.frac (123269262454227669404172638599375906405437650097204624432553863532899392376998337296270650630152847) (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082LogScaleH1 = N3.frac (123269262454227669404172638599375906405437650097204624432553863532899392376998337296270650630152847) (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125) := by simp only [q11EdgeGlobals082LogScaleH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (123269262454227669404172638599375906405437650097204624432553863532899392376998337296270650630152847 : Int) * 367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 = (123269262454227669404172638599375906405437650097204624432553863532899392376998337296270650630152847 : Int) * 367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 := by decide +kernel
  have hBridge25 : ((1 / (3 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH2)) = q11EdgeGlobals082LogScaleH1 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 1 4 q11EdgeGlobals082LogScaleH2 q11EdgeGlobals082LogScaleH1
    q11EdgeGlobals082LogScaleH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082LogScaleH0_exact : hsum (q11EdgeGlobals082LogScaleY ^ 2) 0 6 = q11EdgeGlobals082LogScaleH0 := by
  have hBridge1 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge6 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeGlobals082LogScaleH1 = N3.frac (123269262454227669404172638599375906405437650097204624432553863532899392376998337296270650630152847) (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125) := by simp only [q11EdgeGlobals082LogScaleH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13538676384543528724081 : Int) * (123269262454227669404172638599375906405437650097204624432553863532899392376998337296270650630152847 : Int) * (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 : Int) = (1668902652529150413661783737079873656945262959886919954258338948163422610708760815665495952962065530005919943555919608607 : Int) * 1478333645719739914266225 * 367773616186821836485911898446420877984842640427813506833519713381045312344860712621597728467578125 := by decide +kernel
  have hBridge14 : ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH1) = N3.frac (1668902652529150413661783737079873656945262959886919954258338948163422610708760815665495952962065530005919943555919608607) (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : ((1 : Int) * 543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 + (1668902652529150413661783737079873656945262959886919954258338948163422610708760815665495952962065530005919943555919608607 : Int) * 1) * (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 : Int) = (545361013469525827895156599211276022830243529827474354458250093574409954802582183154911547525415106231056431680618155936732 : Int) * 1 * 543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 := by decide +kernel
  have hBridge20 : ((1 / (1 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH1)) = N3.frac (545361013469525827895156599211276022830243529827474354458250093574409954802582183154911547525415106231056431680618155936732) (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge15 hBridge14).trans (N3.add hInt16 hInt17 hInt18 hInt19)
  have hBridge21 : q11EdgeGlobals082LogScaleH0 = N3.frac (545361013469525827895156599211276022830243529827474354458250093574409954802582183154911547525415106231056431680618155936732) (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125) := by simp only [q11EdgeGlobals082LogScaleH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (545361013469525827895156599211276022830243529827474354458250093574409954802582183154911547525415106231056431680618155936732 : Int) * 543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 = (545361013469525827895156599211276022830243529827474354458250093574409954802582183154911547525415106231056431680618155936732 : Int) * 543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 := by decide +kernel
  have hBridge25 : ((1 / (1 : Rat)) + ((q11EdgeGlobals082LogScaleY ^ 2) * q11EdgeGlobals082LogScaleH1)) = q11EdgeGlobals082LogScaleH0 := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 0 5 q11EdgeGlobals082LogScaleH1 q11EdgeGlobals082LogScaleH0
    q11EdgeGlobals082LogScaleH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge25)
theorem q11EdgeGlobals082LogScaleP0_exact : (q11EdgeGlobals082LogScaleY ^ 2) ^ (0 : Nat) = q11EdgeGlobals082LogScaleP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeGlobals082LogScaleP0 = N3.frac (1) (1) := by simp only [q11EdgeGlobals082LogScaleP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeGlobals082LogScaleP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
theorem q11EdgeGlobals082LogScaleP1_exact : (q11EdgeGlobals082LogScaleY ^ 2) ^ (1 : Nat) = q11EdgeGlobals082LogScaleP1 := by
  have hBridge1 : q11EdgeGlobals082LogScaleP0 = N3.frac (1) (1) := by simp only [q11EdgeGlobals082LogScaleP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge9 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * (13538676384543528724081 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1 * 1478333645719739914266225 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082LogScaleP0 * (q11EdgeGlobals082LogScaleY ^ 2)) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082LogScaleP1 = N3.frac (13538676384543528724081) (1478333645719739914266225) := by simp only [q11EdgeGlobals082LogScaleP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13538676384543528724081 : Int) * 1478333645719739914266225 = (13538676384543528724081 : Int) * 1478333645719739914266225 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082LogScaleP0 * (q11EdgeGlobals082LogScaleY ^ 2)) = q11EdgeGlobals082LogScaleP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 0 q11EdgeGlobals082LogScaleP0 q11EdgeGlobals082LogScaleP1 q11EdgeGlobals082LogScaleP0_exact hBridge19
theorem q11EdgeGlobals082LogScaleP2_exact : (q11EdgeGlobals082LogScaleY ^ 2) ^ (2 : Nat) = q11EdgeGlobals082LogScaleP2 := by
  have hBridge1 : q11EdgeGlobals082LogScaleP1 = N3.frac (13538676384543528724081) (1478333645719739914266225) := by simp only [q11EdgeGlobals082LogScaleP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge9 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge8.trans hBridge7
  have hInt10 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2185470368067017487336377353468202913280175750625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13538676384543528724081 : Int) * (13538676384543528724081 : Int) * (2185470368067017487336377353468202913280175750625 : Int) = (183295758245396634457777597080109119829294561 : Int) * 1478333645719739914266225 * 1478333645719739914266225 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082LogScaleP1 * (q11EdgeGlobals082LogScaleY ^ 2)) = N3.frac (183295758245396634457777597080109119829294561) (2185470368067017487336377353468202913280175750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082LogScaleP2 = N3.frac (183295758245396634457777597080109119829294561) (2185470368067017487336377353468202913280175750625) := by simp only [q11EdgeGlobals082LogScaleP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (2185470368067017487336377353468202913280175750625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2185470368067017487336377353468202913280175750625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (183295758245396634457777597080109119829294561 : Int) * 2185470368067017487336377353468202913280175750625 = (183295758245396634457777597080109119829294561 : Int) * 2185470368067017487336377353468202913280175750625 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082LogScaleP1 * (q11EdgeGlobals082LogScaleY ^ 2)) = q11EdgeGlobals082LogScaleP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 1 q11EdgeGlobals082LogScaleP1 q11EdgeGlobals082LogScaleP2 q11EdgeGlobals082LogScaleP1_exact hBridge19
theorem q11EdgeGlobals082LogScaleP3_exact : (q11EdgeGlobals082LogScaleY ^ 2) ^ (3 : Nat) = q11EdgeGlobals082LogScaleP3 := by
  have hBridge1 : q11EdgeGlobals082LogScaleP2 = N3.frac (183295758245396634457777597080109119829294561) (2185470368067017487336377353468202913280175750625) := by simp only [q11EdgeGlobals082LogScaleP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge9 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge8.trans hBridge7
  have hInt10 : (2185470368067017487336377353468202913280175750625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3230854376836975821676658435358723860411980151127962751372737735460140625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (183295758245396634457777597080109119829294561 : Int) * (13538676384543528724081 : Int) * (3230854376836975821676658435358723860411980151127962751372737735460140625 : Int) = (2481581953543951201255174066731348113383714205435415833266643023441 : Int) * 2185470368067017487336377353468202913280175750625 * 1478333645719739914266225 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082LogScaleP2 * (q11EdgeGlobals082LogScaleY ^ 2)) = N3.frac (2481581953543951201255174066731348113383714205435415833266643023441) (3230854376836975821676658435358723860411980151127962751372737735460140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082LogScaleP3 = N3.frac (2481581953543951201255174066731348113383714205435415833266643023441) (3230854376836975821676658435358723860411980151127962751372737735460140625) := by simp only [q11EdgeGlobals082LogScaleP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (3230854376836975821676658435358723860411980151127962751372737735460140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3230854376836975821676658435358723860411980151127962751372737735460140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2481581953543951201255174066731348113383714205435415833266643023441 : Int) * 3230854376836975821676658435358723860411980151127962751372737735460140625 = (2481581953543951201255174066731348113383714205435415833266643023441 : Int) * 3230854376836975821676658435358723860411980151127962751372737735460140625 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082LogScaleP2 * (q11EdgeGlobals082LogScaleY ^ 2)) = q11EdgeGlobals082LogScaleP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 2 q11EdgeGlobals082LogScaleP2 q11EdgeGlobals082LogScaleP3 q11EdgeGlobals082LogScaleP2_exact hBridge19
theorem q11EdgeGlobals082LogScaleP4_exact : (q11EdgeGlobals082LogScaleY ^ 2) ^ (4 : Nat) = q11EdgeGlobals082LogScaleP4 := by
  have hBridge1 : q11EdgeGlobals082LogScaleP3 = N3.frac (2481581953543951201255174066731348113383714205435415833266643023441) (3230854376836975821676658435358723860411980151127962751372737735460140625) := by simp only [q11EdgeGlobals082LogScaleP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge9 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge8.trans hBridge7
  have hInt10 : (3230854376836975821676658435358723860411980151127962751372737735460140625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2481581953543951201255174066731348113383714205435415833266643023441 : Int) * (13538676384543528724081 : Int) * (4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625 : Int) = (33597334990754888307394035507638494781341095433606285480711847759324109034132986904182721 : Int) * 3230854376836975821676658435358723860411980151127962751372737735460140625 * 1478333645719739914266225 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082LogScaleP3 * (q11EdgeGlobals082LogScaleY ^ 2)) = N3.frac (33597334990754888307394035507638494781341095433606285480711847759324109034132986904182721) (4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082LogScaleP4 = N3.frac (33597334990754888307394035507638494781341095433606285480711847759324109034132986904182721) (4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625) := by simp only [q11EdgeGlobals082LogScaleP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33597334990754888307394035507638494781341095433606285480711847759324109034132986904182721 : Int) * 4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625 = (33597334990754888307394035507638494781341095433606285480711847759324109034132986904182721 : Int) * 4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082LogScaleP3 * (q11EdgeGlobals082LogScaleY ^ 2)) = q11EdgeGlobals082LogScaleP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 3 q11EdgeGlobals082LogScaleP3 q11EdgeGlobals082LogScaleP4 q11EdgeGlobals082LogScaleP3_exact hBridge19
theorem q11EdgeGlobals082LogScaleP5_exact : (q11EdgeGlobals082LogScaleY ^ 2) ^ (5 : Nat) = q11EdgeGlobals082LogScaleP5 := by
  have hBridge1 : q11EdgeGlobals082LogScaleP4 = N3.frac (33597334990754888307394035507638494781341095433606285480711847759324109034132986904182721) (4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625) := by simp only [q11EdgeGlobals082LogScaleP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge9 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge8.trans hBridge7
  have hInt10 : (4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33597334990754888307394035507638494781341095433606285480711847759324109034132986904182721 : Int) * (13538676384543528724081 : Int) * (7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625 : Int) = (454863445822931181279920301482454286743026292793557359878754460563997777130502671469304303273664780547216804401 : Int) * 4776280729698984889427427252550920493309644680880694893941814459494094965517671592488282187890625 * 1478333645719739914266225 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082LogScaleP4 * (q11EdgeGlobals082LogScaleY ^ 2)) = N3.frac (454863445822931181279920301482454286743026292793557359878754460563997777130502671469304303273664780547216804401) (7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082LogScaleP5 = N3.frac (454863445822931181279920301482454286743026292793557359878754460563997777130502671469304303273664780547216804401) (7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625) := by simp only [q11EdgeGlobals082LogScaleP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (454863445822931181279920301482454286743026292793557359878754460563997777130502671469304303273664780547216804401 : Int) * 7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625 = (454863445822931181279920301482454286743026292793557359878754460563997777130502671469304303273664780547216804401 : Int) * 7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082LogScaleP4 * (q11EdgeGlobals082LogScaleY ^ 2)) = q11EdgeGlobals082LogScaleP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 4 q11EdgeGlobals082LogScaleP4 q11EdgeGlobals082LogScaleP5 q11EdgeGlobals082LogScaleP4_exact hBridge19
theorem q11EdgeGlobals082LogScaleP6_exact : (q11EdgeGlobals082LogScaleY ^ 2) ^ (6 : Nat) = q11EdgeGlobals082LogScaleP6 := by
  have hBridge1 : q11EdgeGlobals082LogScaleP5 = N3.frac (454863445822931181279920301482454286743026292793557359878754460563997777130502671469304303273664780547216804401) (7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625) := by simp only [q11EdgeGlobals082LogScaleP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge7 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge9 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge8.trans hBridge7
  have hInt10 : (7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (454863445822931181279920301482454286743026292793557359878754460563997777130502671469304303273664780547216804401 : Int) * (13538676384543528724081 : Int) * (10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625 : Int) = (6158248992155013177990904733095209236257501578217050409586599875524442378675068947718643070090612143042204436211501584655757675480481 : Int) * 7060936504116839967292140460703846093159717751527109539012879930210993924569784705704494176265623905208448204377431640625 * 1478333645719739914266225 := by decide +kernel
  have hBridge14 : (q11EdgeGlobals082LogScaleP5 * (q11EdgeGlobals082LogScaleY ^ 2)) = N3.frac (6158248992155013177990904733095209236257501578217050409586599875524442378675068947718643070090612143042204436211501584655757675480481) (10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeGlobals082LogScaleP6 = N3.frac (6158248992155013177990904733095209236257501578217050409586599875524442378675068947718643070090612143042204436211501584655757675480481) (10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625) := by simp only [q11EdgeGlobals082LogScaleP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt16 : (10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6158248992155013177990904733095209236257501578217050409586599875524442378675068947718643070090612143042204436211501584655757675480481 : Int) * 10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625 = (6158248992155013177990904733095209236257501578217050409586599875524442378675068947718643070090612143042204436211501584655757675480481 : Int) * 10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625 := by decide +kernel
  have hBridge19 : (q11EdgeGlobals082LogScaleP5 * (q11EdgeGlobals082LogScaleY ^ 2)) = q11EdgeGlobals082LogScaleP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeGlobals082LogScaleY ^ 2) 5 q11EdgeGlobals082LogScaleP5 q11EdgeGlobals082LogScaleP6 q11EdgeGlobals082LogScaleP5_exact hBridge19
def q11EdgeGlobals082LogScalePositive : QI := ⟨((52771903643 : Rat) / 274877906944), ((105543807287 : Rat) / 549755813888)⟩
theorem q11EdgeGlobals082LogScalePositive_exact : logPos ((24233 : Rat) / 20000) q11EdgeGlobals082LogScaleK = q11EdgeGlobals082LogScalePositive := by
  refine q11LogPos082_exact ((24233 : Rat) / 20000) q11EdgeGlobals082LogScaleK q11EdgeGlobals082LogScaleDown q11EdgeGlobals082LogScaleUp q11EdgeGlobals082LogScaleY q11EdgeGlobals082LogScaleH0 q11EdgeGlobals082LogScaleP6 q11EdgeGlobals082LogScalePositive
    q11EdgeGlobals082LogScaleDown_exact q11EdgeGlobals082LogScaleUp_exact q11EdgeGlobals082LogScaleY_exact q11EdgeGlobals082LogScaleH0_exact q11EdgeGlobals082LogScaleP6_exact ?_
  have hBridge1 : q11EdgeGlobals082LogScalePositive.lo = N3.frac (52771903643) (274877906944) := by simp only [q11EdgeGlobals082LogScalePositive, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeGlobals082LogScalePositive.hi = N3.frac (105543807287) (549755813888) := by simp only [q11EdgeGlobals082LogScalePositive, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11EdgeGlobals082LogScaleDown = N3.frac (666111631897) (549755813888) := by simp only [q11EdgeGlobals082LogScaleDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : q11EdgeGlobals082LogScaleUp = N3.frac (1332223263795) (1099511627776) := by simp only [q11EdgeGlobals082LogScaleUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge5 : q11EdgeGlobals082LogScaleY = N3.frac (116355818009) (1215867445785) := by simp only [q11EdgeGlobals082LogScaleY, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeGlobals082LogScaleH0 = N3.frac (545361013469525827895156599211276022830243529827474354458250093574409954802582183154911547525415106231056431680618155936732) (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125) := by simp only [q11EdgeGlobals082LogScaleH0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082LogScaleP6 = N3.frac (6158248992155013177990904733095209236257501578217050409586599875524442378675068947718643070090612143042204436211501584655757675480481) (10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625) := by simp only [q11EdgeGlobals082LogScaleP6, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge9 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge10 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt11 : 0 < (1 : Int) := by decide +kernel
  have hInt12 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt13 : (0 : Int) * 549755813888 < (666111631897 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) < q11EdgeGlobals082LogScaleDown := by simpa only [hBridge8, hBridge3] using N3.lt hInt11 hInt12 hInt13
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (1215867445785 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 1215867445785 ≤ (116355818009 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ q11EdgeGlobals082LogScaleY := by simpa only [hBridge8, hBridge5] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (116355818009 : Int) * (545361013469525827895156599211276022830243529827474354458250093574409954802582183154911547525415106231056431680618155936732 : Int) * (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 : Int) = (63455926832463944898093896790382585853101145257755369155458905676551265000567168026438793478359754402800204068438948164795571510206588 : Int) * 1215867445785 * 543692110816996677481494815474196149173298266867587434503991754626246532191873422339246051572453040701050511737062236328125 := by decide +kernel
  have hBridge23 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0) = N3.frac (63455926832463944898093896790382585853101145257755369155458905676551265000567168026438793478359754402800204068438948164795571510206588) (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge6).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2 : Int) * (63455926832463944898093896790382585853101145257755369155458905676551265000567168026438793478359754402800204068438948164795571510206588 : Int) * (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 : Int) = (126911853664927889796187793580765171706202290515510738310917811353102530001134336052877586956719508805600408136877896329591143020413176 : Int) * 1 * 661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 := by decide +kernel
  have hBridge28 : ((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) = N3.frac (126911853664927889796187793580765171706202290515510738310917811353102530001134336052877586956719508805600408136877896329591143020413176) (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge10 hBridge23).trans (N3.mul hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12691735068691684521695294448715375086924163962990317830719008017547068237137332446971851190333464172105284270601327713563875199076170350820557341744384765625 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (116355818009 : Int) * (6158248992155013177990904733095209236257501578217050409586599875524442378675068947718643070090612143042204436211501584655757675480481 : Int) * (12691735068691684521695294448715375086924163962990317830719008017547068237137332446971851190333464172105284270601327713563875199076170350820557341744384765625 : Int) = (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329 : Int) * 1215867445785 * 10438420004326643368840983651943409768775071771497168830023021535854178850468195609394178357130891157101039671538381859879672523899698144775390625 := by decide +kernel
  have hBridge33 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) = N3.frac (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329) (12691735068691684521695294448715375086924163962990317830719008017547068237137332446971851190333464172105284270601327713563875199076170350820557341744384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1215867445785 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (116355818009 : Int) * (116355818009 : Int) * (1478333645719739914266225 : Int) = (13538676384543528724081 : Int) * 1215867445785 * 1215867445785 := by decide +kernel
  have hBridge38 : (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) = N3.frac (13538676384543528724081) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge5).trans (N3.mul hInt34 hInt35 hInt36 hInt37)
  have hBridge39 : (q11EdgeGlobals082LogScaleY ^ 2) = (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleY) := pow_two q11EdgeGlobals082LogScaleY
  have hBridge40 : (q11EdgeGlobals082LogScaleY ^ 2) = N3.frac (13538676384543528724081) (1478333645719739914266225) := hBridge39.trans hBridge38
  have hInt41 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt44 : ((1 : Int) * 1478333645719739914266225 - (13538676384543528724081 : Int) * 1) * (1478333645719739914266225 : Int) = (1464794969335196385542144 : Int) * 1 * 1478333645719739914266225 := by decide +kernel
  have hBridge45 : ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2)) = N3.frac (1464794969335196385542144) (1478333645719739914266225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge9 hBridge40).trans (N3.sub hInt41 hInt42 hInt43 hInt44)
  have hInt46 : (12691735068691684521695294448715375086924163962990317830719008017547068237137332446971851190333464172105284270601327713563875199076170350820557341744384765625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1478333645719739914266225 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (12575503327399127775436302517258235603546337976657803408733549868248158445427150546696881978534257370525872266127768510948944781681062041679717990400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1464794969335196385542144 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329 : Int) * 1478333645719739914266225 * (12575503327399127775436302517258235603546337976657803408733549868248158445427150546696881978534257370525872266127768510948944781681062041679717990400000000000 : Int) = (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329 : Int) * 12691735068691684521695294448715375086924163962990317830719008017547068237137332446971851190333464172105284270601327713563875199076170350820557341744384765625 * (1464794969335196385542144 : Int) := by decide +kernel
  have hBridge51 : ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))) = N3.frac (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329) (12575503327399127775436302517258235603546337976657803408733549868248158445427150546696881978534257370525872266127768510948944781681062041679717990400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge33 hBridge45).trans (N3.div hInt46 hInt49 hInt47 hInt48 hInt50)
  have hInt52 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12575503327399127775436302517258235603546337976657803408733549868248158445427150546696881978534257370525872266127768510948944781681062041679717990400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2 : Int) * (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329 : Int) * (6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000 : Int) = (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329 : Int) * 1 * 12575503327399127775436302517258235603546337976657803408733549868248158445427150546696881978534257370525872266127768510948944781681062041679717990400000000000 := by decide +kernel
  have hBridge56 : ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2)))) = N3.frac (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329) (6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge10 hBridge51).trans (N3.mul hInt52 hInt53 hInt54 hInt55)
  have hInt57 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : ((1332223263795 : Int) * 549755813888 - (666111631897 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge61 : (q11EdgeGlobals082LogScaleUp - q11EdgeGlobals082LogScaleDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge4 hBridge3).trans (N3.sub hInt57 hInt58 hInt59 hInt60)
  have hInt62 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt63 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1332223263794 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (666111631897 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1 : Int) * 549755813888 * (1332223263794 : Int) = (1 : Int) * 1099511627776 * (666111631897 : Int) := by decide +kernel
  have hBridge67 : ((q11EdgeGlobals082LogScaleUp - q11EdgeGlobals082LogScaleDown) / q11EdgeGlobals082LogScaleDown) = N3.frac (1) (1332223263794) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge61 hBridge3).trans (N3.div hInt62 hInt65 hInt63 hInt64 hInt66)
  have hInt68 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
  have hBridge69 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
  have hBridge70 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt68
  have hBridge71 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge70.trans hBridge69
  have hBridge72 : (693147180559945309417 : Rat) = N3.frac (693147180559945309417) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (693147180559945309417 : Int)
  have hInt73 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt77 : (693147180559945309417 : Int) * 1 * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
  have hBridge78 : ((693147180559945309417 : Rat) / ((10 : Rat)^21)) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge72 hBridge71).trans (N3.div hInt73 hInt76 hInt74 hInt75 hInt77)
  have hBridge79 : (693147180559945309418 : Rat) = N3.frac (693147180559945309418) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (693147180559945309418 : Int)
  have hInt80 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt81 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt82 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (693147180559945309418 : Int) * 1 * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
  have hBridge85 : ((693147180559945309418 : Rat) / ((10 : Rat)^21)) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge79 hBridge71).trans (N3.div hInt80 hInt83 hInt81 hInt82 hInt84)
  have hBridge86 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge87 : (q11EdgeGlobals082LogScaleK : Rat) = (0 : Rat) := by simp only [q11EdgeGlobals082LogScaleK, Int.cast_zero]
  have hBridge88 : (q11EdgeGlobals082LogScaleK : Rat) = N3.frac (0) (1) := hBridge87.trans hBridge86
  have hInt89 : 0 < (1 : Int) := by decide +kernel
  have hInt90 : 0 < (1 : Int) := by decide +kernel
  have hInt91 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge92 : (0 : Rat) ≤ (q11EdgeGlobals082LogScaleK : Rat) := by simpa only [hBridge8, hBridge88] using N3.le hInt89 hInt90 hInt91
  have hInt93 : (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((126911853664927889796187793580765171706202290515510738310917811353102530001134336052877586956719508805600408136877896329591143020413176 : Int) * 6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000 - (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329 : Int) * 661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125) * (161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 : Int) = (30983307466213438490822651618693000428280111655325828496113049353208158074572813690908512485833903329577715127180527887615052024570024008907256972830333735113 : Int) * 661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 * 6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) - ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) = N3.frac (30983307466213438490822651618693000428280111655325828496113049353208158074572813690908512485833903329577715127180527887615052024570024008907256972830333735113) (161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge28 hBridge56).trans (N3.sub hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt101 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge102 : ((q11EdgeGlobals082LogScaleK : Rat) * ((693147180559945309417 : Rat) / ((10 : Rat)^21))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge88 hBridge78).trans (N3.mul hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : ((30983307466213438490822651618693000428280111655325828496113049353208158074572813690908512485833903329577715127180527887615052024570024008907256972830333735113 : Int) * 1 + (0 : Int) * 161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000) * (161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 : Int) = (30983307466213438490822651618693000428280111655325828496113049353208158074572813690908512485833903329577715127180527887615052024570024008907256972830333735113 : Int) * 161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 * 1 := by decide +kernel
  have hBridge107 : ((((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) - ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) + ((q11EdgeGlobals082LogScaleK : Rat) * ((693147180559945309417 : Rat) / ((10 : Rat)^21)))) = N3.frac (30983307466213438490822651618693000428280111655325828496113049353208158074572813690908512485833903329577715127180527887615052024570024008907256972830333735113) (161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge102).trans (N3.add hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((126911853664927889796187793580765171706202290515510738310917811353102530001134336052877586956719508805600408136877896329591143020413176 : Int) * 6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000 + (716548098985296382055306435381282885163753737896053396158637324041624070844323385026277568799892297655224214985997927816820447002211728867782329 : Int) * 661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125) * (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Int) = (18589984479750132775942338099783103695177810506058540712795028056526580874324170235927112651759151346865665759076097638390599950918772475112022304947327936801 : Int) * 661057538072516919814256527894330765471421003060260826795529433084114828417846915553645656488044861464042931472009024803857380908203125 * 6287751663699563887718151258629117801773168988328901704366774934124079222713575273348440989267128685262936133063884255474472390840531020839858995200000000000 := by decide +kernel
  have hBridge112 : (((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) + ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) = N3.frac (18589984479750132775942338099783103695177810506058540712795028056526580874324170235927112651759151346865665759076097638390599950918772475112022304947327936801) (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge28 hBridge56).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1332223263794 : Int) ≠ 0 := by decide +kernel
  have hInt115 : (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt116 : ((18589984479750132775942338099783103695177810506058540712795028056526580874324170235927112651759151346865665759076097638390599950918772475112022304947327936801 : Int) * 1332223263794 + (1 : Int) * 96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000) * (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Int) = (18589984479822816820916308916986531181433443463025104533103286262435488890813173592219293232240108321667293993187301864198273497183077633912635353267327936801 : Int) * 96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 * 1332223263794 := by decide +kernel
  have hBridge117 : ((((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) + ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) + ((q11EdgeGlobals082LogScaleUp - q11EdgeGlobals082LogScaleDown) / q11EdgeGlobals082LogScaleDown)) = N3.frac (18589984479822816820916308916986531181433443463025104533103286262435488890813173592219293232240108321667293993187301864198273497183077633912635353267327936801) (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge112 hBridge67).trans (N3.add hInt113 hInt114 hInt115 hInt116)
  have hInt118 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt119 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt120 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt121 : (0 : Int) * (346573590279972654709 : Int) * (1 : Int) = (0 : Int) * 1 * 500000000000000000000 := by decide +kernel
  have hBridge122 : ((q11EdgeGlobals082LogScaleK : Rat) * ((693147180559945309418 : Rat) / ((10 : Rat)^21))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge88 hBridge85).trans (N3.mul hInt118 hInt119 hInt120 hInt121)
  have hInt123 : (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt126 : ((18589984479822816820916308916986531181433443463025104533103286262435488890813173592219293232240108321667293993187301864198273497183077633912635353267327936801 : Int) * 1 + (0 : Int) * 96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000) * (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Int) = (18589984479822816820916308916986531181433443463025104533103286262435488890813173592219293232240108321667293993187301864198273497183077633912635353267327936801 : Int) * 96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 * 1 := by decide +kernel
  have hBridge127 : (((((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) + ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) + ((q11EdgeGlobals082LogScaleUp - q11EdgeGlobals082LogScaleDown) / q11EdgeGlobals082LogScaleDown)) + ((q11EdgeGlobals082LogScaleK : Rat) * ((693147180559945309418 : Rat) / ((10 : Rat)^21)))) = N3.frac (18589984479822816820916308916986531181433443463025104533103286262435488890813173592219293232240108321667293993187301864198273497183077633912635353267327936801) (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge117 hBridge122).trans (N3.add hInt123 hInt124 hInt125 hInt126)
  have hInt128 : 0 < (161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 : Nat) := by decide +kernel
  have hInt129 : (211087614572 : Int) * 161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 ≤ (30983307466213438490822651618693000428280111655325828496113049353208158074572813690908512485833903329577715127180527887615052024570024008907256972830333735113 : Int) * 1099511627776 := by decide +kernel
  have hInt130 : (30983307466213438490822651618693000428280111655325828496113049353208158074572813690908512485833903329577715127180527887615052024570024008907256972830333735113 : Int) * 1099511627776 < ((211087614572 : Int) + 1) * 161385626034955473118099215638147356912178004033775143745413889975851366716315098682609985391189636255082027415306362557178124698240296201556380876800000000000 := by decide +kernel
  have hBridge131 : (rdn ((((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) - ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) + ((q11EdgeGlobals082LogScaleK : Rat) * ((693147180559945309417 : Rat) / ((10 : Rat)^21))))) = N3.frac (211087614572) 1099511627776 := root129_rdn_cert (211087614572 : Int) hInt128 hBridge107 hInt129 hInt130
  have hInt132 : 0 < (96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 : Nat) := by decide +kernel
  have hInt133 : ((211087614574 : Int) - 1) * 96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 < (18589984479822816820916308916986531181433443463025104533103286262435488890813173592219293232240108321667293993187301864198273497183077633912635353267327936801 : Int) * 1099511627776 := by decide +kernel
  have hInt134 : (18589984479822816820916308916986531181433443463025104533103286262435488890813173592219293232240108321667293993187301864198273497183077633912635353267327936801 : Int) * 1099511627776 ≤ (211087614574 : Int) * 96831375620973283870859529382888414147306802420265086247248333985510820029789059209565991234713781753049216449183817534306874818944177720933828526080000000000 := by decide +kernel
  have hBridge135 : (rup (((((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) + ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) + ((q11EdgeGlobals082LogScaleUp - q11EdgeGlobals082LogScaleDown) / q11EdgeGlobals082LogScaleDown)) + ((q11EdgeGlobals082LogScaleK : Rat) * ((693147180559945309418 : Rat) / ((10 : Rat)^21))))) = N3.frac (211087614574) 1099511627776 := root129_rup_cert (211087614574 : Int) hInt132 hBridge127 hInt133 hInt134
  have hInt136 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt137 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt138 : (211087614572 : Int) * 274877906944 = (52771903643 : Int) * 1099511627776 := by decide +kernel
  have hBridge139 : (rdn ((((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) - ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) + ((q11EdgeGlobals082LogScaleK : Rat) * ((693147180559945309417 : Rat) / ((10 : Rat)^21))))) = q11EdgeGlobals082LogScalePositive.lo := by simpa only [hBridge131, hBridge1] using N3.eq hInt136 hInt137 hInt138
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (211087614574 : Int) * 549755813888 = (105543807287 : Int) * 1099511627776 := by decide +kernel
  have hBridge143 : (rup (((((2 : Rat) * (q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleH0)) + ((2 : Rat) * ((q11EdgeGlobals082LogScaleY * q11EdgeGlobals082LogScaleP6) / ((1 : Rat) - (q11EdgeGlobals082LogScaleY ^ 2))))) + ((q11EdgeGlobals082LogScaleUp - q11EdgeGlobals082LogScaleDown) / q11EdgeGlobals082LogScaleDown)) + ((q11EdgeGlobals082LogScaleK : Rat) * ((693147180559945309418 : Rat) / ((10 : Rat)^21))))) = q11EdgeGlobals082LogScalePositive.hi := by simpa only [hBridge135, hBridge2] using N3.eq hInt140 hInt141 hInt142
  simp only [q11QIFields082, q11LogPosFinish082, if_neg (not_le_of_gt hBridge14), abs_of_nonneg hBridge18, rnd, add, smul, if_pos hBridge92, L2]
  exact ⟨hBridge139, hBridge143⟩
def q11EdgeGlobals082LogScaleValue : QI := ⟨((52771903643 : Rat) / 274877906944), ((105543807287 : Rat) / 549755813888)⟩
theorem q11EdgeGlobals082LogScaleValue_exact : logI ((24233 : Rat) / 20000) = q11EdgeGlobals082LogScaleValue := by
  refine q11LogI082_exact ((24233 : Rat) / 20000) q11EdgeGlobals082LogScaleK q11EdgeGlobals082LogScalePositive q11EdgeGlobals082LogScaleValue q11EdgeGlobals082LogScaleK_exact q11EdgeGlobals082LogScalePositive_exact ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeGlobals082LogScaleValue.lo = N3.frac (52771903643) (274877906944) := by simp only [q11EdgeGlobals082LogScaleValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : q11EdgeGlobals082LogScaleValue.hi = N3.frac (105543807287) (549755813888) := by simp only [q11EdgeGlobals082LogScaleValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge4 : ((24233 : Rat) / 20000) = N3.frac (24233) (20000) := by simp only [N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20000 < (24233 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < ((24233 : Rat) / 20000) := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeGlobals082LogScalePositive.lo = N3.frac (52771903643) (274877906944) := by simp only [q11EdgeGlobals082LogScalePositive, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11EdgeGlobals082LogScalePositive.hi = N3.frac (105543807287) (549755813888) := by simp only [q11EdgeGlobals082LogScalePositive, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52771903643 : Int) * 274877906944 = (52771903643 : Int) * 274877906944 := by decide +kernel
  have hBridge14 : q11EdgeGlobals082LogScalePositive.lo = q11EdgeGlobals082LogScaleValue.lo := by simpa only [hBridge9, hBridge2] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (105543807287 : Int) * 549755813888 = (105543807287 : Int) * 549755813888 := by decide +kernel
  have hBridge18 : q11EdgeGlobals082LogScalePositive.hi = q11EdgeGlobals082LogScaleValue.hi := by simpa only [hBridge10, hBridge3] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
def q11EdgeGlobals082L2 : QI := ⟨((693147180559945309417 : Rat) / 1000000000000000000000), ((346573590279972654709 : Rat) / 500000000000000000000)⟩
def q11EdgeGlobals082L11 : QI := ⟨((1257187716482548928405104471 : Rat) / 524288000000000000000000000), ((157148464642155793327314923 : Rat) / 65536000000000000000000000)⟩
def q11EdgeGlobals082MLC : QI := ⟨((4462013570425458314171 : Rat) / 51539607552000000000000), ((8924027140935469454039 : Rat) / 103079215104000000000000)⟩
theorem q11EdgeGlobals082L2_exact : q11QIFields082 L2 q11EdgeGlobals082L2 := by
  have hN3W0001 : (10 : Int) ^ (21 : Nat) = 1000000000000000000000 := by decide +kernel
  have hN3W0002 : (10 : Rat)^21 = ((1000000000000000000000 : Int) : Rat) := by
    simpa only [Int.cast_pow, Int.cast_ofNat] using congrArg (fun x : Int => (x : Rat)) hN3W0001
  have hN3W0003 : (693147180559945309417 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (693147180559945309417)
  have hN3W0004 : (1000000000000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1000000000000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1000000000000000000000)
  have hN3W0005 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0006 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0007 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0008 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0009 : ((693147180559945309417 : Int) * (1)) * (1000000000000000000000) = (693147180559945309417) * (1) * (1000000000000000000000) := by decide +kernel
  have hN3W0010 : (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1000000000000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0005 hN3W0008 hN3W0006 hN3W0007 hN3W0009
  have hN3W0011 : ((693147180559945309417 : Rat) / (1000000000000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) := by rw [hN3W0003, hN3W0004]; exact hN3W0010
  have hN3W0012 : (693147180559945309417 : Rat) / (10 : Rat)^21 = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) := by rw [hN3W0002]; exact hN3W0011
  have hN3W0013 : (693147180559945309418 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309418) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (693147180559945309418)
  have hN3W0014 : (1000000000000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1000000000000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1000000000000000000000)
  have hN3W0015 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0016 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0017 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0018 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0019 : ((693147180559945309418 : Int) * (1)) * (500000000000000000000) = (346573590279972654709) * (1) * (1000000000000000000000) := by decide +kernel
  have hN3W0020 : (Li2Lean.P0.Q11Data.N3.frac (693147180559945309418) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1000000000000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0015 hN3W0018 hN3W0016 hN3W0017 hN3W0019
  have hN3W0021 : ((693147180559945309418 : Rat) / (1000000000000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) := by rw [hN3W0013, hN3W0014]; exact hN3W0020
  have hN3W0022 : (693147180559945309418 : Rat) / (10 : Rat)^21 = (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) := by rw [hN3W0002]; exact hN3W0021
  have hN3W0023 : Li2Lean.P0.CA.Contour.L2 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold Li2Lean.P0.CA.Contour.L2; rw [hN3W0012, hN3W0022]
  have hN3W0024 : q11EdgeGlobals082L2 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
  change q11QIFields082 Li2Lean.P0.CA.Contour.L2 q11EdgeGlobals082L2
  have hN3FieldEquality : Li2Lean.P0.CA.Contour.L2 = q11EdgeGlobals082L2 := hN3W0023.trans hN3W0024.symm
  rw [hN3FieldEquality]
  exact ⟨rfl, rfl⟩
theorem q11EdgeGlobals082L2_eq : L2 = q11EdgeGlobals082L2 := q11QIFields082_sound q11EdgeGlobals082L2_exact
theorem q11EdgeGlobals082L11_eq : L11 = q11EdgeGlobals082L11 := by
  unfold L11
  rw [q11EdgeGlobals082L2_eq, q11EdgeGlobals082Log11Value_exact]
  apply q11QIFields082_sound
  unfold q11QIFields082
  have hN3W0001 : q11EdgeGlobals082L2 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
  have hN3W0002 : q11EdgeGlobals082Log11Value = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1874390349211) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (234298793823) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082Log11Value Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
  have hN3W0003 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0004 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hN3W0005 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0006 : ((693147180559945309417 : Int) * (1099511627776) + (1874390349211) * (1000000000000000000000)) * (524288000000000000000000000) = (1257187716482548928405104471) * (1000000000000000000000) * (1099511627776) := by decide +kernel
  have hN3W0007 : (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1874390349211) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0003  hN3W0004 hN3W0005 hN3W0006
  have hN3W0008 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0009 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hN3W0010 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0011 : ((346573590279972654709 : Int) * (137438953472) + (234298793823) * (500000000000000000000)) * (65536000000000000000000000) = (157148464642155793327314923) * (500000000000000000000) * (137438953472) := by decide +kernel
  have hN3W0012 : (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (234298793823) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0008  hN3W0009 hN3W0010 hN3W0011
  have hN3W0013 : (Li2Lean.P0.CA.Contour.QI.add q11EdgeGlobals082L2 q11EdgeGlobals082Log11Value) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0002]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0007, hN3W0012]
  have hN3W0014 : q11EdgeGlobals082L11 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L11 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
  change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.add q11EdgeGlobals082L2 q11EdgeGlobals082Log11Value) q11EdgeGlobals082L11
  have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.add q11EdgeGlobals082L2 q11EdgeGlobals082Log11Value) = q11EdgeGlobals082L11 := hN3W0013.trans hN3W0014.symm
  rw [hN3FieldEquality]
  exact ⟨rfl, rfl⟩
theorem q11EdgeGlobals082MLC_eq : q11MLC = q11EdgeGlobals082MLC := by
  unfold q11MLC
  rw [q11EdgeGlobals082LogScaleValue_exact]
  apply q11QIFields082_sound
  unfold q11QIFields082
  have hN3W0001 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
  have hN3W0002 : (676422605576 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (676422605576) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (676422605576)
  have hN3W0003 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
  have hN3W0004 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0005 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0006 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0007 : ((2 : Int) * (676422605576)) * (1) = (1352845211152) * (1) * (1) := by decide +kernel
  have hN3W0008 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (676422605576) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1352845211152) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0004  hN3W0005 hN3W0006 hN3W0007
  have hN3W0009 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0010 : (1 : Int) ≠ 0 := by decide +kernel
  have hN3W0011 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0012 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0013 : ((1352845211152 : Int) * (1)) * (187500000000) = (84552825697) * (1) * (3000000000000) := by decide +kernel
  have hN3W0014 : (Li2Lean.P0.Q11Data.N3.frac (1352845211152) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (84552825697) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0009 hN3W0012 hN3W0010 hN3W0011 hN3W0013
  have hN3W0015 : (2 : Rat) * (676422605576 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1352845211152) (1)) := by rw [hN3W0001, hN3W0002]; exact hN3W0008
  have hN3W0016 : Li2Lean.P0.Q11Data.q11ContourMassQ = (Li2Lean.P0.Q11Data.N3.frac (84552825697) (187500000000)) := by unfold Li2Lean.P0.Q11Data.q11ContourMassQ; rw [hN3W0015, hN3W0003]; exact hN3W0014
  have hN3W0017 : q11EdgeGlobals082LogScaleValue = ((⟨(Li2Lean.P0.Q11Data.N3.frac (52771903643) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (105543807287) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082LogScaleValue Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
  have hN3W0018 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0019 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hN3W0020 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0021 : ((84552825697 : Int) * (52771903643)) * (51539607552000000000000) = (4462013570425458314171) * (187500000000) * (274877906944) := by decide +kernel
  have hN3W0022 : (Li2Lean.P0.Q11Data.N3.frac (84552825697) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (52771903643) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0018  hN3W0019 hN3W0020 hN3W0021
  have hN3W0023 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0024 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hN3W0025 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
  have hN3W0026 : ((84552825697 : Int) * (105543807287)) * (103079215104000000000000) = (8924027140935469454039) * (187500000000) * (549755813888) := by decide +kernel
  have hN3W0027 : (Li2Lean.P0.Q11Data.N3.frac (84552825697) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (105543807287) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0023  hN3W0024 hN3W0025 hN3W0026
  have hN3W0028 : (0 : Int) < 1 := by decide +kernel
  have hN3W0029 : (0 : Int) < (187500000000) := by decide +kernel
  have hN3W0030 : (0 : Int) * (187500000000) ≤ (84552825697) * 1 := by decide +kernel
  have hN3W0031 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (84552825697) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0]; exact Li2Lean.P0.Q11Data.N3.le hN3W0028 hN3W0029 hN3W0030
  have hN3W0032 : (Li2Lean.P0.CA.Contour.QI.smul Li2Lean.P0.Q11Data.q11ContourMassQ q11EdgeGlobals082LogScaleValue) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0031]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0022, hN3W0027]
  have hN3W0033 : q11EdgeGlobals082MLC = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082MLC Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
  change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.smul Li2Lean.P0.Q11Data.q11ContourMassQ q11EdgeGlobals082LogScaleValue) q11EdgeGlobals082MLC
  have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.smul Li2Lean.P0.Q11Data.q11ContourMassQ q11EdgeGlobals082LogScaleValue) = q11EdgeGlobals082MLC := hN3W0032.trans hN3W0033.symm
  rw [hN3FieldEquality]
  exact ⟨rfl, rfl⟩

end Li2Lean.P0.Q11Data
end
