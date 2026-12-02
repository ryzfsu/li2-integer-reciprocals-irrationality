/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G013.Coordinates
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

def q11EdgeS005G013082P06U : Rat := ((-45352051596379595319 : Rat) / 213081574157867845000)
def q11EdgeS005G013082P06LogArgument : Rat := ((57347884407537768091178482750854206711761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082P06AtanArgument : Rat := ((-45352051596379595319 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082P06U_exact : q11EdgeS005G013082X - pinnedEdge 6 = q11EdgeS005G013082P06U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (32 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (-45352051596379595319 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 6) = N3.frac (-45352051596379595319) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P06U = N3.frac (-45352051596379595319) (213081574157867845000) := by simp only [q11EdgeS005G013082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-45352051596379595319 : Int) * 213081574157867845000 = (-45352051596379595319 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 6) = q11EdgeS005G013082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P06LogArgument_exact : q11EdgeS005G013082P06U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P06LogArgument := by
  have hBridge1 : q11EdgeS005G013082P06U = N3.frac (-45352051596379595319) (213081574157867845000) := by simp only [q11EdgeS005G013082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-45352051596379595319 : Int) * (-45352051596379595319 : Int) * (45403757245594933818098316484944025000000 : Int) = (2056808584000677000201920250854206711761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P06U * q11EdgeS005G013082P06U) = N3.frac (2056808584000677000201920250854206711761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06U ^ 2) = (q11EdgeS005G013082P06U * q11EdgeS005G013082P06U) := pow_two q11EdgeS005G013082P06U
  have hBridge8 : (q11EdgeS005G013082P06U ^ 2) = N3.frac (2056808584000677000201920250854206711761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47028108966250000 : Int) * (47028108966250000 : Int) * (1816150289823797352723932659397761 : Int) = (2211643032941483643639062500000000 : Int) * 42616314831573569 * 42616314831573569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G013082Y * q11EdgeS005G013082Y) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G013082Y ^ 2) = (q11EdgeS005G013082Y * q11EdgeS005G013082Y) := pow_two q11EdgeS005G013082Y
  have hBridge16 : (q11EdgeS005G013082Y ^ 2) = N3.frac (2211643032941483643639062500000000) (1816150289823797352723932659397761) := hBridge15.trans hBridge14
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1816150289823797352723932659397761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2056808584000677000201920250854206711761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (57347884407537768091178482750854206711761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P06U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P06LogArgument = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57347884407537768091178482750854206711761 : Int) * 45403757245594933818098316484944025000000 = (57347884407537768091178482750854206711761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P06U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P06AtanArgument_exact : q11EdgeS005G013082P06U / q11EdgeS005G013082Y = q11EdgeS005G013082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P06U = N3.frac (-45352051596379595319) (213081574157867845000) := by simp only [q11EdgeS005G013082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-45352051596379595319 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (-45352051596379595319 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P06U / q11EdgeS005G013082Y) = N3.frac (-45352051596379595319) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P06AtanArgument = N3.frac (-45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-45352051596379595319 : Int) * 235140544831250000000 = (-45352051596379595319 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P06U / q11EdgeS005G013082Y) = q11EdgeS005G013082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P06LogK : Int := 0
def q11EdgeS005G013082P06LogDown : Rat := ((347188589445 : Rat) / 274877906944)
def q11EdgeS005G013082P06LogUp : Rat := ((1388754357781 : Rat) / 1099511627776)
def q11EdgeS005G013082P06LogY : Rat := ((72310682501 : Rat) / 622066496389)
theorem q11EdgeS005G013082P06LogK_exact : logRed q11EdgeS005G013082P06LogArgument = q11EdgeS005G013082P06LogK := by
  have hBridge1 : q11EdgeS005G013082P06LogArgument = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (15808220238589290522433144115266069969841 : Int) * 57347884407537768091178482750854206711761 + (-19966805434796320725917541183252875231242 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P06LogArgument.num = (57347884407537768091178482750854206711761 : Int) ∧ q11EdgeS005G013082P06LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (15808220238589290522433144115266069969841) (-19966805434796320725917541183252875231242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57347884407537768091178482750854206711761 := by decide +kernel
  have hInt6 : (57347884407537768091178482750854206711761 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 57347884407537768091178482750854206711761 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45403757245594933818098316484944025000000 := by decide +kernel
  have hInt9 : (45403757245594933818098316484944025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 45403757245594933818098316484944025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57347884407537768091178482750854206711761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (57347884407537768091178482750854206711761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P06LogArgument / pow2z (0 : Int)) = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (57347884407537768091178482750854206711761 : Int) * 3 ≤ (4 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G013082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 45403757245594933818098316484944025000000 ≤ (57347884407537768091178482750854206711761 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G013082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57347884407537768091178482750854206711761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G013082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G013082P06LogDown_exact : rdn (q11EdgeS005G013082P06LogArgument / pow2z q11EdgeS005G013082P06LogK) = q11EdgeS005G013082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogArgument = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (57347884407537768091178482750854206711761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (57347884407537768091178482750854206711761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P06LogArgument / pow2z q11EdgeS005G013082P06LogK) = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45403757245594933818098316484944025000000 : Nat) := by decide +kernel
  have hInt17 : (1388754357780 : Int) * 45403757245594933818098316484944025000000 ≤ (57347884407537768091178482750854206711761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (57347884407537768091178482750854206711761 : Int) * 1099511627776 < ((1388754357780 : Int)+1) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P06LogArgument / pow2z q11EdgeS005G013082P06LogK)) = N3.frac (1388754357780) 1099511627776 := root129_rdn_cert (1388754357780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P06LogDown = N3.frac (347188589445) (274877906944) := by simp only [q11EdgeS005G013082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1388754357780 : Int) * 274877906944 = (347188589445 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P06LogArgument / pow2z q11EdgeS005G013082P06LogK)) = q11EdgeS005G013082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P06LogUp_exact : rup (q11EdgeS005G013082P06LogArgument / pow2z q11EdgeS005G013082P06LogK) = q11EdgeS005G013082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogArgument = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (57347884407537768091178482750854206711761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (57347884407537768091178482750854206711761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P06LogArgument / pow2z q11EdgeS005G013082P06LogK) = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (45403757245594933818098316484944025000000 : Nat) := by decide +kernel
  have hInt17 : ((1388754357781 : Int)-1) * 45403757245594933818098316484944025000000 < (57347884407537768091178482750854206711761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (57347884407537768091178482750854206711761 : Int) * 1099511627776 ≤ (1388754357781 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P06LogArgument / pow2z q11EdgeS005G013082P06LogK)) = N3.frac (1388754357781) 1099511627776 := root129_rup_cert (1388754357781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P06LogUp = N3.frac (1388754357781) (1099511627776) := by simp only [q11EdgeS005G013082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1388754357781 : Int) * 1099511627776 = (1388754357781 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P06LogArgument / pow2z q11EdgeS005G013082P06LogK)) = q11EdgeS005G013082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P06LogY_exact : logCoordinate q11EdgeS005G013082P06LogDown = q11EdgeS005G013082P06LogY := by
  have hBridge1 : q11EdgeS005G013082P06LogDown = N3.frac (347188589445) (274877906944) := by simp only [q11EdgeS005G013082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((347188589445 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (72310682501 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P06LogDown - (1 : Rat)) = N3.frac (72310682501) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((347188589445 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (622066496389 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P06LogDown + (1 : Rat)) = N3.frac (622066496389) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (72310682501 : Int) * 274877906944 * (622066496389 : Int) = (72310682501 : Int) * 274877906944 * (622066496389 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P06LogDown - (1 : Rat)) / (q11EdgeS005G013082P06LogDown + (1 : Rat))) = N3.frac (72310682501) (622066496389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P06LogDown = ((q11EdgeS005G013082P06LogDown - (1 : Rat)) / (q11EdgeS005G013082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P06LogDown = N3.frac (72310682501) (622066496389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72310682501 : Int) * 622066496389 = (72310682501 : Int) * 622066496389 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P06LogDown = q11EdgeS005G013082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P06LogH0 : Rat := ((30202230538717982042718701069077014006871971333673545777037242941747072419237040571651836468856009239663440781562753803788 : Rat) / 30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465)
def q11EdgeS005G013082P06LogH1 : Rat := ((26110630183551912117963948507670721466509836998586817192988958950112304028634797279099030689576323 : Rat) / 77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665)
def q11EdgeS005G013082P06LogH2 : Rat := ((40548032979751321652255793830620347776236600267756511665848343416250204768 : Rat) / 200781691153900147803297231999108679298358410825429496157708421959390502865)
def q11EdgeS005G013082P06LogH3 : Rat := ((14982104567143582079539050714173923979093580435839 : Rat) / 103772070154881184385002857192442018799860975741413)
def q11EdgeS005G013082P06LogH4 : Rat := ((4303693498460387098967540 : Rat) / 38309705867038889253892779)
def q11EdgeS005G013082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P06LogP1 : Rat := ((5228834803760427615001 : Rat) / 386966725929685750039321)
def q11EdgeS005G013082P06LogP2 : Rat := ((27340713405016349566537277517262109080230001 : Rat) / 149743246976740525808084931013624846753046141041)
def q11EdgeS005G013082P06LogP3 : Rat := ((142960073811788756884526533329422791332500232688791208420957845001 : Rat) / 57945654012669595325626906781849546695052932417151369742484393061873161)
def q11EdgeS005G013082P06LogP4 : Rat := ((747514609495240711650983633005152486121579470761694985313746090622314051101071060460001 : Rat) / 22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681)
def q11EdgeS005G013082P06LogP5 : Rat := ((3908630406448099647620020572261876234916283597414830087949488963461501300186014717259768322717023434388075001 : Rat) / 8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601)
def q11EdgeS005G013082P06LogP6 : Rat := ((20437582704272089548583317354547355656872521186895535529082534491218978312084185194461393126640638630108469791836609683885940690001 : Rat) / 3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921)
theorem q11EdgeS005G013082P06LogH6_exact : hsum (q11EdgeS005G013082P06LogY ^ 2) 6 0 = q11EdgeS005G013082P06LogH6 := by
  have hBridge1 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge8 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P06LogH5_exact : hsum (q11EdgeS005G013082P06LogY ^ 2) 5 1 = q11EdgeS005G013082P06LogH5 := by
  have hBridge1 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge8 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5228834803760427615001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 386966725929685750039321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH6)) = q11EdgeS005G013082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 5 0 q11EdgeS005G013082P06LogH6 q11EdgeS005G013082P06LogH5 q11EdgeS005G013082P06LogH6_exact hBridge32
theorem q11EdgeS005G013082P06LogH4_exact : hsum (q11EdgeS005G013082P06LogY ^ 2) 4 2 = q11EdgeS005G013082P06LogH4 := by
  have hBridge1 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge8 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogH4 = N3.frac (4303693498460387098967540) (38309705867038889253892779) := by simp only [q11EdgeS005G013082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4256633985226543250432531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5228834803760427615001 : Int) * (1 : Int) * (4256633985226543250432531 : Int) = (5228834803760427615001 : Int) * 386966725929685750039321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH5) = N3.frac (5228834803760427615001) (4256633985226543250432531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4256633985226543250432531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (38309705867038889253892779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4256633985226543250432531 + (5228834803760427615001 : Int) * 9) * (38309705867038889253892779 : Int) = (4303693498460387098967540 : Int) * 9 * 4256633985226543250432531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH5)) = N3.frac (4303693498460387098967540) (38309705867038889253892779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38309705867038889253892779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38309705867038889253892779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4303693498460387098967540 : Int) * 38309705867038889253892779 = (4303693498460387098967540 : Int) * 38309705867038889253892779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH5)) = q11EdgeS005G013082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 4 1 q11EdgeS005G013082P06LogH5 q11EdgeS005G013082P06LogH4 q11EdgeS005G013082P06LogH5_exact hBridge32
theorem q11EdgeS005G013082P06LogH3_exact : hsum (q11EdgeS005G013082P06LogY ^ 2) 3 3 = q11EdgeS005G013082P06LogH3 := by
  have hBridge1 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge8 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogH3 = N3.frac (14982104567143582079539050714173923979093580435839) (103772070154881184385002857192442018799860975741413) := by simp only [q11EdgeS005G013082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P06LogH4 = N3.frac (4303693498460387098967540) (38309705867038889253892779) := by simp only [q11EdgeS005G013082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38309705867038889253892779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14824581450697312055000408170348859828551567963059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5228834803760427615001 : Int) * (4303693498460387098967540 : Int) * (14824581450697312055000408170348859828551567963059 : Int) = (22503302349467146362663220546437735791716067540 : Int) * 386966725929685750039321 * 38309705867038889253892779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH4) = N3.frac (22503302349467146362663220546437735791716067540) (14824581450697312055000408170348859828551567963059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14824581450697312055000408170348859828551567963059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (103772070154881184385002857192442018799860975741413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14824581450697312055000408170348859828551567963059 + (22503302349467146362663220546437735791716067540 : Int) * 7) * (103772070154881184385002857192442018799860975741413 : Int) = (14982104567143582079539050714173923979093580435839 : Int) * 7 * 14824581450697312055000408170348859828551567963059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH4)) = N3.frac (14982104567143582079539050714173923979093580435839) (103772070154881184385002857192442018799860975741413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103772070154881184385002857192442018799860975741413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (103772070154881184385002857192442018799860975741413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14982104567143582079539050714173923979093580435839 : Int) * 103772070154881184385002857192442018799860975741413 = (14982104567143582079539050714173923979093580435839 : Int) * 103772070154881184385002857192442018799860975741413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH4)) = q11EdgeS005G013082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 3 2 q11EdgeS005G013082P06LogH4 q11EdgeS005G013082P06LogH3 q11EdgeS005G013082P06LogH4_exact hBridge32
theorem q11EdgeS005G013082P06LogH2_exact : hsum (q11EdgeS005G013082P06LogY ^ 2) 2 4 = q11EdgeS005G013082P06LogH2 := by
  have hBridge1 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge8 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogH2 = N3.frac (40548032979751321652255793830620347776236600267756511665848343416250204768) (200781691153900147803297231999108679298358410825429496157708421959390502865) := by simp only [q11EdgeS005G013082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P06LogH3 = N3.frac (14982104567143582079539050714173923979093580435839) (103772070154881184385002857192442018799860975741413) := by simp only [q11EdgeS005G013082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103772070154881184385002857192442018799860975741413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40156338230780029560659446399821735859671682165085899231541684391878100573 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5228834803760427615001 : Int) * (14982104567143582079539050714173923979093580435839 : Int) * (40156338230780029560659446399821735859671682165085899231541684391878100573 : Int) = (78338949794258418319269486159722383312983620534122486861331804874420839 : Int) * 386966725929685750039321 * 103772070154881184385002857192442018799860975741413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH3) = N3.frac (78338949794258418319269486159722383312983620534122486861331804874420839) (40156338230780029560659446399821735859671682165085899231541684391878100573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40156338230780029560659446399821735859671682165085899231541684391878100573 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (200781691153900147803297231999108679298358410825429496157708421959390502865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40156338230780029560659446399821735859671682165085899231541684391878100573 + (78338949794258418319269486159722383312983620534122486861331804874420839 : Int) * 5) * (200781691153900147803297231999108679298358410825429496157708421959390502865 : Int) = (40548032979751321652255793830620347776236600267756511665848343416250204768 : Int) * 5 * 40156338230780029560659446399821735859671682165085899231541684391878100573 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH3)) = N3.frac (40548032979751321652255793830620347776236600267756511665848343416250204768) (200781691153900147803297231999108679298358410825429496157708421959390502865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (200781691153900147803297231999108679298358410825429496157708421959390502865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (200781691153900147803297231999108679298358410825429496157708421959390502865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40548032979751321652255793830620347776236600267756511665848343416250204768 : Int) * 200781691153900147803297231999108679298358410825429496157708421959390502865 = (40548032979751321652255793830620347776236600267756511665848343416250204768 : Int) * 200781691153900147803297231999108679298358410825429496157708421959390502865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH3)) = q11EdgeS005G013082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 2 3 q11EdgeS005G013082P06LogH3 q11EdgeS005G013082P06LogH2 q11EdgeS005G013082P06LogH3_exact hBridge32
theorem q11EdgeS005G013082P06LogH1_exact : hsum (q11EdgeS005G013082P06LogY ^ 2) 1 5 = q11EdgeS005G013082P06LogH1 := by
  have hBridge1 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge8 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogH1 = N3.frac (26110630183551912117963948507670721466509836998586817192988958950112304028634797279099030689576323) (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665) := by simp only [q11EdgeS005G013082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P06LogH2 = N3.frac (40548032979751321652255793830620347776236600267756511665848343416250204768) (200781691153900147803297231999108679298358410825429496157708421959390502865) := by simp only [q11EdgeS005G013082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (200781691153900147803297231999108679298358410825429496157708421959390502865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5228834803760427615001 : Int) * (40548032979751321652255793830620347776236600267756511665848343416250204768 : Int) * (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 : Int) = (212018966068549348952336747090042845526552192666229138893358006741833475694180884502408118524768 : Int) * 386966725929685750039321 * 200781691153900147803297231999108679298358410825429496157708421959390502865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH2) = N3.frac (212018966068549348952336747090042845526552192666229138893358006741833475694180884502408118524768) (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 + (212018966068549348952336747090042845526552192666229138893358006741833475694180884502408118524768 : Int) * 3) * (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 : Int) = (26110630183551912117963948507670721466509836998586817192988958950112304028634797279099030689576323 : Int) * 3 * 77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH2)) = N3.frac (26110630183551912117963948507670721466509836998586817192988958950112304028634797279099030689576323) (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26110630183551912117963948507670721466509836998586817192988958950112304028634797279099030689576323 : Int) * 77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 = (26110630183551912117963948507670721466509836998586817192988958950112304028634797279099030689576323 : Int) * 77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH2)) = q11EdgeS005G013082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 1 4 q11EdgeS005G013082P06LogH2 q11EdgeS005G013082P06LogH1 q11EdgeS005G013082P06LogH2_exact hBridge32
theorem q11EdgeS005G013082P06LogH0_exact : hsum (q11EdgeS005G013082P06LogY ^ 2) 0 6 = q11EdgeS005G013082P06LogH0 := by
  have hBridge1 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge8 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P06LogH0 = N3.frac (30202230538717982042718701069077014006871971333673545777037242941747072419237040571651836468856009239663440781562753803788) (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465) := by simp only [q11EdgeS005G013082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P06LogH1 = N3.frac (26110630183551912117963948507670721466509836998586817192988958950112304028634797279099030689576323) (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665) := by simp only [q11EdgeS005G013082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5228834803760427615001 : Int) * (26110630183551912117963948507670721466509836998586817192988958950112304028634797279099030689576323 : Int) * (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 : Int) = (136528171851873760476258838846945056799994654518682860000040077758589731656402528883402479058204167080534796690049221323 : Int) * 386966725929685750039321 * 77695833652450088307034835281742035862949854417761764162286802830111411658821849183789867713154665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH1) = N3.frac (136528171851873760476258838846945056799994654518682860000040077758589731656402528883402479058204167080534796690049221323) (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 + (136528171851873760476258838846945056799994654518682860000040077758589731656402528883402479058204167080534796690049221323 : Int) * 1) * (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 : Int) = (30202230538717982042718701069077014006871971333673545777037242941747072419237040571651836468856009239663440781562753803788 : Int) * 1 * 30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH1)) = N3.frac (30202230538717982042718701069077014006871971333673545777037242941747072419237040571651836468856009239663440781562753803788) (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30202230538717982042718701069077014006871971333673545777037242941747072419237040571651836468856009239663440781562753803788 : Int) * 30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 = (30202230538717982042718701069077014006871971333673545777037242941747072419237040571651836468856009239663440781562753803788 : Int) * 30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P06LogY ^ 2) * q11EdgeS005G013082P06LogH1)) = q11EdgeS005G013082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 0 5 q11EdgeS005G013082P06LogH1 q11EdgeS005G013082P06LogH0 q11EdgeS005G013082P06LogH1_exact hBridge32
theorem q11EdgeS005G013082P06LogP0_exact : (q11EdgeS005G013082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P06LogP0 := by
  have hBridge1 : q11EdgeS005G013082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P06LogP1_exact : (q11EdgeS005G013082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P06LogP1 := by
  have hBridge1 : q11EdgeS005G013082P06LogP1 = N3.frac (5228834803760427615001) (386966725929685750039321) := by simp only [q11EdgeS005G013082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge10 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5228834803760427615001 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 1 * 386966725929685750039321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P06LogP0 * (q11EdgeS005G013082P06LogY ^ 2)) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5228834803760427615001 : Int) * 386966725929685750039321 = (5228834803760427615001 : Int) * 386966725929685750039321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P06LogP0 * (q11EdgeS005G013082P06LogY ^ 2)) = q11EdgeS005G013082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 0 q11EdgeS005G013082P06LogP0 q11EdgeS005G013082P06LogP1 q11EdgeS005G013082P06LogP0_exact hBridge19
theorem q11EdgeS005G013082P06LogP2_exact : (q11EdgeS005G013082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P06LogP2 := by
  have hBridge1 : q11EdgeS005G013082P06LogP2 = N3.frac (27340713405016349566537277517262109080230001) (149743246976740525808084931013624846753046141041) := by simp only [q11EdgeS005G013082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P06LogP1 = N3.frac (5228834803760427615001) (386966725929685750039321) := by simp only [q11EdgeS005G013082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge10 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge9.trans hBridge8
  have hInt11 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (149743246976740525808084931013624846753046141041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5228834803760427615001 : Int) * (5228834803760427615001 : Int) * (149743246976740525808084931013624846753046141041 : Int) = (27340713405016349566537277517262109080230001 : Int) * 386966725929685750039321 * 386966725929685750039321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P06LogP1 * (q11EdgeS005G013082P06LogY ^ 2)) = N3.frac (27340713405016349566537277517262109080230001) (149743246976740525808084931013624846753046141041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (149743246976740525808084931013624846753046141041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (149743246976740525808084931013624846753046141041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27340713405016349566537277517262109080230001 : Int) * 149743246976740525808084931013624846753046141041 = (27340713405016349566537277517262109080230001 : Int) * 149743246976740525808084931013624846753046141041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P06LogP1 * (q11EdgeS005G013082P06LogY ^ 2)) = q11EdgeS005G013082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 1 q11EdgeS005G013082P06LogP1 q11EdgeS005G013082P06LogP2 q11EdgeS005G013082P06LogP1_exact hBridge19
theorem q11EdgeS005G013082P06LogP3_exact : (q11EdgeS005G013082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P06LogP3 := by
  have hBridge1 : q11EdgeS005G013082P06LogP3 = N3.frac (142960073811788756884526533329422791332500232688791208420957845001) (57945654012669595325626906781849546695052932417151369742484393061873161) := by simp only [q11EdgeS005G013082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P06LogP2 = N3.frac (27340713405016349566537277517262109080230001) (149743246976740525808084931013624846753046141041) := by simp only [q11EdgeS005G013082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge10 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge9.trans hBridge8
  have hInt11 : (149743246976740525808084931013624846753046141041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (57945654012669595325626906781849546695052932417151369742484393061873161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27340713405016349566537277517262109080230001 : Int) * (5228834803760427615001 : Int) * (57945654012669595325626906781849546695052932417151369742484393061873161 : Int) = (142960073811788756884526533329422791332500232688791208420957845001 : Int) * 149743246976740525808084931013624846753046141041 * 386966725929685750039321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P06LogP2 * (q11EdgeS005G013082P06LogY ^ 2)) = N3.frac (142960073811788756884526533329422791332500232688791208420957845001) (57945654012669595325626906781849546695052932417151369742484393061873161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57945654012669595325626906781849546695052932417151369742484393061873161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (57945654012669595325626906781849546695052932417151369742484393061873161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142960073811788756884526533329422791332500232688791208420957845001 : Int) * 57945654012669595325626906781849546695052932417151369742484393061873161 = (142960073811788756884526533329422791332500232688791208420957845001 : Int) * 57945654012669595325626906781849546695052932417151369742484393061873161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P06LogP2 * (q11EdgeS005G013082P06LogY ^ 2)) = q11EdgeS005G013082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 2 q11EdgeS005G013082P06LogP2 q11EdgeS005G013082P06LogP3 q11EdgeS005G013082P06LogP2_exact hBridge19
theorem q11EdgeS005G013082P06LogP4_exact : (q11EdgeS005G013082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P06LogP4 := by
  have hBridge1 : q11EdgeS005G013082P06LogP4 = N3.frac (747514609495240711650983633005152486121579470761694985313746090622314051101071060460001) (22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681) := by simp only [q11EdgeS005G013082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P06LogP3 = N3.frac (142960073811788756884526533329422791332500232688791208420957845001) (57945654012669595325626906781849546695052932417151369742484393061873161) := by simp only [q11EdgeS005G013082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge10 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge9.trans hBridge8
  have hInt11 : (57945654012669595325626906781849546695052932417151369742484393061873161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (142960073811788756884526533329422791332500232688791208420957845001 : Int) * (5228834803760427615001 : Int) * (22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681 : Int) = (747514609495240711650983633005152486121579470761694985313746090622314051101071060460001 : Int) * 57945654012669595325626906781849546695052932417151369742484393061873161 * 386966725929685750039321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P06LogP3 * (q11EdgeS005G013082P06LogY ^ 2)) = N3.frac (747514609495240711650983633005152486121579470761694985313746090622314051101071060460001) (22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (747514609495240711650983633005152486121579470761694985313746090622314051101071060460001 : Int) * 22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681 = (747514609495240711650983633005152486121579470761694985313746090622314051101071060460001 : Int) * 22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P06LogP3 * (q11EdgeS005G013082P06LogY ^ 2)) = q11EdgeS005G013082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 3 q11EdgeS005G013082P06LogP3 q11EdgeS005G013082P06LogP4 q11EdgeS005G013082P06LogP3_exact hBridge19
theorem q11EdgeS005G013082P06LogP5_exact : (q11EdgeS005G013082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P06LogP5 := by
  have hBridge1 : q11EdgeS005G013082P06LogP5 = N3.frac (3908630406448099647620020572261876234916283597414830087949488963461501300186014717259768322717023434388075001) (8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601) := by simp only [q11EdgeS005G013082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P06LogP4 = N3.frac (747514609495240711650983633005152486121579470761694985313746090622314051101071060460001) (22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681) := by simp only [q11EdgeS005G013082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge10 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge9.trans hBridge8
  have hInt11 : (22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (747514609495240711650983633005152486121579470761694985313746090622314051101071060460001 : Int) * (5228834803760427615001 : Int) * (8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601 : Int) = (3908630406448099647620020572261876234916283597414830087949488963461501300186014717259768322717023434388075001 : Int) * 22423040015137110622520875983186734736782064767030812168048139344909498314234299908741664563681 * 386966725929685750039321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P06LogP4 * (q11EdgeS005G013082P06LogY ^ 2)) = N3.frac (3908630406448099647620020572261876234916283597414830087949488963461501300186014717259768322717023434388075001) (8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3908630406448099647620020572261876234916283597414830087949488963461501300186014717259768322717023434388075001 : Int) * 8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601 = (3908630406448099647620020572261876234916283597414830087949488963461501300186014717259768322717023434388075001 : Int) * 8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P06LogP4 * (q11EdgeS005G013082P06LogY ^ 2)) = q11EdgeS005G013082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 4 q11EdgeS005G013082P06LogP4 q11EdgeS005G013082P06LogP5 q11EdgeS005G013082P06LogP4_exact hBridge19
theorem q11EdgeS005G013082P06LogP6_exact : (q11EdgeS005G013082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P06LogP6 := by
  have hBridge1 : q11EdgeS005G013082P06LogP6 = N3.frac (20437582704272089548583317354547355656872521186895535529082534491218978312084185194461393126640638630108469791836609683885940690001) (3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921) := by simp only [q11EdgeS005G013082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P06LogP5 = N3.frac (3908630406448099647620020572261876234916283597414830087949488963461501300186014717259768322717023434388075001) (8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601) := by simp only [q11EdgeS005G013082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge10 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge9.trans hBridge8
  have hInt11 : (8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3908630406448099647620020572261876234916283597414830087949488963461501300186014717259768322717023434388075001 : Int) * (5228834803760427615001 : Int) * (3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921 : Int) = (20437582704272089548583317354547355656872521186895535529082534491218978312084185194461393126640638630108469791836609683885940690001 : Int) * 8676970380047938898194067021711419610410382879986973424830361576908653012288784427927397976853623397570824238058500601 * 386966725929685750039321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P06LogP5 * (q11EdgeS005G013082P06LogY ^ 2)) = N3.frac (20437582704272089548583317354547355656872521186895535529082534491218978312084185194461393126640638630108469791836609683885940690001) (3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20437582704272089548583317354547355656872521186895535529082534491218978312084185194461393126640638630108469791836609683885940690001 : Int) * 3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921 = (20437582704272089548583317354547355656872521186895535529082534491218978312084185194461393126640638630108469791836609683885940690001 : Int) * 3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P06LogP5 * (q11EdgeS005G013082P06LogY ^ 2)) = q11EdgeS005G013082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06LogY ^ 2) 5 q11EdgeS005G013082P06LogP5 q11EdgeS005G013082P06LogP6 q11EdgeS005G013082P06LogP5_exact hBridge19
def q11EdgeS005G013082P06LogPositive : QI := ⟨((256781147769 : Rat) / 1099511627776), ((128390573887 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082P06LogPositive_exact : logPos q11EdgeS005G013082P06LogArgument q11EdgeS005G013082P06LogK = q11EdgeS005G013082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P06LogArgument q11EdgeS005G013082P06LogK q11EdgeS005G013082P06LogDown q11EdgeS005G013082P06LogUp q11EdgeS005G013082P06LogY q11EdgeS005G013082P06LogH0 q11EdgeS005G013082P06LogP6 q11EdgeS005G013082P06LogPositive
    q11EdgeS005G013082P06LogDown_exact q11EdgeS005G013082P06LogUp_exact q11EdgeS005G013082P06LogY_exact q11EdgeS005G013082P06LogH0_exact q11EdgeS005G013082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P06LogDown = N3.frac (347188589445) (274877906944) := by simp only [q11EdgeS005G013082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P06LogUp = N3.frac (1388754357781) (1099511627776) := by simp only [q11EdgeS005G013082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P06LogY = N3.frac (72310682501) (622066496389) := by simp only [q11EdgeS005G013082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P06LogH0 = N3.frac (30202230538717982042718701069077014006871971333673545777037242941747072419237040571651836468856009239663440781562753803788) (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465) := by simp only [q11EdgeS005G013082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P06LogP6 = N3.frac (20437582704272089548583317354547355656872521186895535529082534491218978312084185194461393126640638630108469791836609683885940690001) (3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921) := by simp only [q11EdgeS005G013082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (347188589445 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (622066496389 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 622066496389 ≤ (72310682501 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G013082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (72310682501 : Int) * (30202230538717982042718701069077014006871971333673545777037242941747072419237040571651836468856009239663440781562753803788 : Int) * (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 : Int) = (2183943903307242187070451411861157228968048951265241298666229410813075791953703605435571488013019858815225482452799584912944119113788 : Int) * 622066496389 * 30065702366866108282242442230230068950071976679154862917037202863988482687580638042768433989797805072582905984872704582465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0) = N3.frac (2183943903307242187070451411861157228968048951265241298666229410813075791953703605435571488013019858815225482452799584912944119113788) (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2183943903307242187070451411861157228968048951265241298666229410813075791953703605435571488013019858815225482452799584912944119113788 : Int) * (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 : Int) = (4367887806614484374140902823722314457936097902530482597332458821626151583907407210871142976026039717630450964905599169825888238227576 : Int) * 1 * 18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) = N3.frac (4367887806614484374140902823722314457936097902530482597332458821626151583907407210871142976026039717630450964905599169825888238227576) (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2088711940237449587547112680016595947363625679611704591105623676896961197842158113224360751225532662994045645325418191781052163714517520379729872498133269 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (72310682501 : Int) * (20437582704272089548583317354547355656872521186895535529082534491218978312084185194461393126640638630108469791836609683885940690001 : Int) * (2088711940237449587547112680016595947363625679611704591105623676896961197842158113224360751225532662994045645325418191781052163714517520379729872498133269 : Int) = (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501 : Int) * 622066496389 * 3357698818956011974278106792657761791787218102494426494937434743899628187764034069091146645436883676691531535388159571472979779980834052131921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) = N3.frac (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501) (2088711940237449587547112680016595947363625679611704591105623676896961197842158113224360751225532662994045645325418191781052163714517520379729872498133269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (622066496389 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (72310682501 : Int) * (72310682501 : Int) * (386966725929685750039321 : Int) = (5228834803760427615001 : Int) * 622066496389 * 622066496389 := by decide +kernel
  have hBridge36 : (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) = N3.frac (5228834803760427615001) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G013082P06LogY ^ 2) = (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogY) := pow_two q11EdgeS005G013082P06LogY
  have hBridge38 : (q11EdgeS005G013082P06LogY ^ 2) = N3.frac (5228834803760427615001) (386966725929685750039321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 386966725929685750039321 - (5228834803760427615001 : Int) * 1) * (386966725929685750039321 : Int) = (381737891125925322424320 : Int) * 1 * 386966725929685750039321 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2)) = N3.frac (381737891125925322424320) (386966725929685750039321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2088711940237449587547112680016595947363625679611704591105623676896961197842158113224360751225532662994045645325418191781052163714517520379729872498133269 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (386966725929685750039321 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2060488506654356305541844205353911540087290497316756446094972302424382368198640544874617581149849186151755912476820381904533540825328304711915119554068480 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (381737891125925322424320 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501 : Int) * 386966725929685750039321 * (2060488506654356305541844205353911540087290497316756446094972302424382368198640544874617581149849186151755912476820381904533540825328304711915119554068480 : Int) = (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501 : Int) * 2088711940237449587547112680016595947363625679611704591105623676896961197842158113224360751225532662994045645325418191781052163714517520379729872498133269 * (381737891125925322424320 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))) = N3.frac (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501) (2060488506654356305541844205353911540087290497316756446094972302424382368198640544874617581149849186151755912476820381904533540825328304711915119554068480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2060488506654356305541844205353911540087290497316756446094972302424382368198640544874617581149849186151755912476820381904533540825328304711915119554068480 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501 : Int) * (1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240 : Int) = (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501 : Int) * 1 * 2060488506654356305541844205353911540087290497316756446094972302424382368198640544874617581149849186151755912476820381904533540825328304711915119554068480 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2)))) = N3.frac (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501) (1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G013082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G013082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G013082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G013082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1388754357781 : Int) * 274877906944 - (347188589445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G013082P06LogUp - q11EdgeS005G013082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1388754357780 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (347188589445 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1388754357780 : Int) = (1 : Int) * 1099511627776 * (347188589445 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G013082P06LogUp - q11EdgeS005G013082P06LogDown) / q11EdgeS005G013082P06LogDown) = N3.frac (1) (1388754357780) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4367887806614484374140902823722314457936097902530482597332458821626151583907407210871142976026039717630450964905599169825888238227576 : Int) * 1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240 - (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501 : Int) * 18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885) * (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) = (55579609332047175213628444386714435419101457305191717490808305098341759139418423379282986119451609665627059654904702679936970216939338480064990887731187213 : Int) * 18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 * 1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) = N3.frac (55579609332047175213628444386714435419101457305191717490808305098341759139418423379282986119451609665627059654904702679936970216939338480064990887731187213) (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G013082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((55579609332047175213628444386714435419101457305191717490808305098341759139418423379282986119451609665627059654904702679936970216939338480064990887731187213 : Int) * 1 + (0 : Int) * 237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440) * (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) = (55579609332047175213628444386714435419101457305191717490808305098341759139418423379282986119451609665627059654904702679936970216939338480064990887731187213 : Int) * 237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) + ((q11EdgeS005G013082P06LogK : Rat) * L2.lo)) = N3.frac (55579609332047175213628444386714435419101457305191717490808305098341759139418423379282986119451609665627059654904702679936970216939338480064990887731187213) (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (47597284503715630658016601143675356576016410488017073904793860186003232705388596586603666124561516200105561578214550821994724793065083838845239261698981888 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4367887806614484374140902823722314457936097902530482597332458821626151583907407210871142976026039717630450964905599169825888238227576 : Int) * 1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240 + (1477855554016548043663448675569997083473235178176998751497852203418917113190724407179982742082654904705649138308446644519738233132379176372501 : Int) * 18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885) * (47597284503715630658016601143675356576016410488017073904793860186003232705388596586603666124561516200105561578214550821994724793065083838845239261698981888 : Int) = (11115921866545988895916817916577389741442959191551270428625215704306753371479592617115420159113752338493849244175742516367094513341491508754430013443056535 : Int) * 18702866132830864701002051182433954293169170302173580744352913161969951923911469990178126070077741172024020168741942773772627675218885 * 1030244253327178152770922102676955770043645248658378223047486151212191184099320272437308790574924593075877956238410190952266770412664152355957559777034240 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) = N3.frac (11115921866545988895916817916577389741442959191551270428625215704306753371479592617115420159113752338493849244175742516367094513341491508754430013443056535) (47597284503715630658016601143675356576016410488017073904793860186003232705388596586603666124561516200105561578214550821994724793065083838845239261698981888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (47597284503715630658016601143675356576016410488017073904793860186003232705388596586603666124561516200105561578214550821994724793065083838845239261698981888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1388754357780 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((11115921866545988895916817916577389741442959191551270428625215704306753371479592617115420159113752338493849244175742516367094513341491508754430013443056535 : Int) * 1388754357780 + (1 : Int) * 47597284503715630658016601143675356576016410488017073904793860186003232705388596586603666124561516200105561578214550821994724793065083838845239261698981888) * (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) = (55579609332901311302798968635239385247497402812943808959431763784493150534652339393732603822783909410198417212903023785571346797484752396902922591410663923 : Int) * 47597284503715630658016601143675356576016410488017073904793860186003232705388596586603666124561516200105561578214550821994724793065083838845239261698981888 * 1388754357780 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) + ((q11EdgeS005G013082P06LogUp - q11EdgeS005G013082P06LogDown) / q11EdgeS005G013082P06LogDown)) = N3.frac (55579609332901311302798968635239385247497402812943808959431763784493150534652339393732603822783909410198417212903023785571346797484752396902922591410663923) (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G013082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((55579609332901311302798968635239385247497402812943808959431763784493150534652339393732603822783909410198417212903023785571346797484752396902922591410663923 : Int) * 1 + (0 : Int) * 237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440) * (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Int) = (55579609332901311302798968635239385247497402812943808959431763784493150534652339393732603822783909410198417212903023785571346797484752396902922591410663923 : Int) * 237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) + ((q11EdgeS005G013082P06LogUp - q11EdgeS005G013082P06LogDown) / q11EdgeS005G013082P06LogDown)) + ((q11EdgeS005G013082P06LogK : Rat) * L2.hi)) = N3.frac (55579609332901311302798968635239385247497402812943808959431763784493150534652339393732603822783909410198417212903023785571346797484752396902922591410663923) (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Nat) := by decide +kernel
  have hInt113 : (256781147769 : Int) * 237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 ≤ (55579609332047175213628444386714435419101457305191717490808305098341759139418423379282986119451609665627059654904702679936970216939338480064990887731187213 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (55579609332047175213628444386714435419101457305191717490808305098341759139418423379282986119451609665627059654904702679936970216939338480064990887731187213 : Int) * 1099511627776 < ((256781147769 : Int)+1) * 237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) + ((q11EdgeS005G013082P06LogK : Rat) * L2.lo))) = N3.frac (256781147769) 1099511627776 := root129_rdn_cert (256781147769 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 : Nat) := by decide +kernel
  have hInt117 : ((256781147774 : Int)-1) * 237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 < (55579609332901311302798968635239385247497402812943808959431763784493150534652339393732603822783909410198417212903023785571346797484752396902922591410663923 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (55579609332901311302798968635239385247497402812943808959431763784493150534652339393732603822783909410198417212903023785571346797484752396902922591410663923 : Int) * 1099511627776 ≤ (256781147774 : Int) * 237986422518578153290083005718376782880082052440085369523969300930016163526942982933018330622807581000527807891072754109973623965325419194226196308494909440 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) + ((q11EdgeS005G013082P06LogUp - q11EdgeS005G013082P06LogDown) / q11EdgeS005G013082P06LogDown)) + ((q11EdgeS005G013082P06LogK : Rat) * L2.hi))) = N3.frac (256781147774) 1099511627776 := root129_rup_cert (256781147774 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G013082P06LogPositive.lo = N3.frac (256781147769) (1099511627776) := by simp only [q11EdgeS005G013082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G013082P06LogPositive.hi = N3.frac (128390573887) (549755813888) := by simp only [q11EdgeS005G013082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (256781147769 : Int) * 1099511627776 = (256781147769 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) + ((q11EdgeS005G013082P06LogK : Rat) * L2.lo))) = q11EdgeS005G013082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (256781147774 : Int) * 549755813888 = (128390573887 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G013082P06LogY * q11EdgeS005G013082P06LogP6) / ((1 : Rat) - (q11EdgeS005G013082P06LogY ^ 2))))) + ((q11EdgeS005G013082P06LogUp - q11EdgeS005G013082P06LogDown) / q11EdgeS005G013082P06LogDown)) + ((q11EdgeS005G013082P06LogK : Rat) * L2.hi))) = q11EdgeS005G013082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G013082P06LogValue : QI := ⟨((256781147769 : Rat) / 1099511627776), ((128390573887 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082P06LogValue_exact : logI q11EdgeS005G013082P06LogArgument = q11EdgeS005G013082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P06LogArgument q11EdgeS005G013082P06LogK q11EdgeS005G013082P06LogPositive q11EdgeS005G013082P06LogValue q11EdgeS005G013082P06LogK_exact q11EdgeS005G013082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P06LogArgument = N3.frac (57347884407537768091178482750854206711761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (57347884407537768091178482750854206711761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P06LogPositive.lo = N3.frac (256781147769) (1099511627776) := by simp only [q11EdgeS005G013082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P06LogPositive.hi = N3.frac (128390573887) (549755813888) := by simp only [q11EdgeS005G013082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P06LogValue.lo = N3.frac (256781147769) (1099511627776) := by simp only [q11EdgeS005G013082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P06LogValue.hi = N3.frac (128390573887) (549755813888) := by simp only [q11EdgeS005G013082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (256781147769 : Int) * 1099511627776 = (256781147769 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P06LogPositive.lo = q11EdgeS005G013082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (128390573887 : Int) * 549755813888 = (128390573887 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P06LogPositive.hi = q11EdgeS005G013082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P06AtanMagnitude : Rat := ((45352051596379595319 : Rat) / 235140544831250000000)
def q11EdgeS005G013082P06AtanReduced : Rat := ((45352051596379595319 : Rat) / 235140544831250000000)
def q11EdgeS005G013082P06AtanRatio : Rat := ((-53732338445731618724 : Rat) / 985914230921379595319)
def q11EdgeS005G013082P06AtanDown : Rat := ((-59923398057 : Rat) / 1099511627776)
def q11EdgeS005G013082P06AtanUp : Rat := ((-7490424757 : Rat) / 137438953472)
def q11EdgeS005G013082P06AtanIndex : Nat := 1
theorem q11EdgeS005G013082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P06AtanArgument = q11EdgeS005G013082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P06AtanArgument = N3.frac (-45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-45352051596379595319 : Int) * 1 < (0 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G013082P06AtanArgument) = N3.frac (45352051596379595319) (235140544831250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-45352051596379595319) (235140544831250000000))
  have hBridge8 : q11EdgeS005G013082P06AtanMagnitude = N3.frac (45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (45352051596379595319 : Int) * 235140544831250000000 = (45352051596379595319 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G013082P06AtanArgument) = q11EdgeS005G013082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G013082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P06AtanMagnitude = q11EdgeS005G013082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P06AtanMagnitude = N3.frac (45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (45352051596379595319 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P06AtanReduced = N3.frac (45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (45352051596379595319 : Int) * 235140544831250000000 = (45352051596379595319 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P06AtanMagnitude = q11EdgeS005G013082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P06AtanIndex_exact : atIdx q11EdgeS005G013082P06AtanReduced = q11EdgeS005G013082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P06AtanReduced = N3.frac (45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 235140544831250000000 ≤ (45352051596379595319 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (45352051596379595319 : Int) * 8 < (3 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G013082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G013082P06AtanIndex]
theorem q11EdgeS005G013082P06AtanRatio_exact : (q11EdgeS005G013082P06AtanReduced - (q11EdgeS005G013082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P06AtanReduced * ((q11EdgeS005G013082P06AtanIndex : Rat) / 4)) = q11EdgeS005G013082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P06AtanReduced = N3.frac (45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G013082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G013082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((45352051596379595319 : Int) * 4 - (1 : Int) * 235140544831250000000) * (235140544831250000000 : Int) = (-13433084611432904681 : Int) * 235140544831250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P06AtanReduced - ((q11EdgeS005G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-13433084611432904681) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45352051596379595319 : Int) * (1 : Int) * (940562179325000000000 : Int) = (45352051596379595319 : Int) * 235140544831250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P06AtanReduced * ((q11EdgeS005G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (45352051596379595319) (940562179325000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 940562179325000000000 + (45352051596379595319 : Int) * 1) * (940562179325000000000 : Int) = (985914230921379595319 : Int) * 1 * 940562179325000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P06AtanReduced * ((q11EdgeS005G013082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (985914230921379595319) (940562179325000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (985914230921379595319 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (985914230921379595319 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-13433084611432904681 : Int) * 940562179325000000000 * (985914230921379595319 : Int) = (-53732338445731618724 : Int) * 235140544831250000000 * (985914230921379595319 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P06AtanReduced - ((q11EdgeS005G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P06AtanReduced * ((q11EdgeS005G013082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-53732338445731618724) (985914230921379595319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P06AtanRatio = N3.frac (-53732338445731618724) (985914230921379595319) := by simp only [q11EdgeS005G013082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (985914230921379595319 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (985914230921379595319 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-53732338445731618724 : Int) * 985914230921379595319 = (-53732338445731618724 : Int) * 985914230921379595319 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P06AtanReduced - ((q11EdgeS005G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P06AtanReduced * ((q11EdgeS005G013082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P06AtanDown_exact : rdn q11EdgeS005G013082P06AtanRatio = q11EdgeS005G013082P06AtanDown := by
  have hBridge1 : q11EdgeS005G013082P06AtanRatio = N3.frac (-53732338445731618724) (985914230921379595319) := by simp only [q11EdgeS005G013082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (985914230921379595319 : Nat) := by decide +kernel
  have hInt3 : (-59923398057 : Int) * 985914230921379595319 ≤ (-53732338445731618724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-53732338445731618724 : Int) * 1099511627776 < ((-59923398057 : Int)+1) * 985914230921379595319 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P06AtanRatio) = N3.frac (-59923398057) 1099511627776 := root129_rdn_cert (-59923398057 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59923398057 : Int) * 1099511627776 = (-59923398057 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P06AtanRatio) = q11EdgeS005G013082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P06AtanUp_exact : rup q11EdgeS005G013082P06AtanRatio = q11EdgeS005G013082P06AtanUp := by
  have hBridge1 : q11EdgeS005G013082P06AtanRatio = N3.frac (-53732338445731618724) (985914230921379595319) := by simp only [q11EdgeS005G013082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (985914230921379595319 : Nat) := by decide +kernel
  have hInt3 : ((-59923398056 : Int)-1) * 985914230921379595319 < (-53732338445731618724 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-53732338445731618724 : Int) * 1099511627776 ≤ (-59923398056 : Int) * 985914230921379595319 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P06AtanRatio) = N3.frac (-59923398056) 1099511627776 := root129_rup_cert (-59923398056 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P06AtanUp = N3.frac (-7490424757) (137438953472) := by simp only [q11EdgeS005G013082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-59923398056 : Int) * 137438953472 = (-7490424757 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P06AtanRatio) = q11EdgeS005G013082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P06AtanH0 : Rat := ((993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G013082P06AtanH1 : Rat := ((820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G013082P06AtanH2 : Rat := ((135759250279392451053076248844115198832477736206213145276557428973001841357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G013082P06AtanH3 : Rat := ((16039468367864113722216404216920194013415728266471 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G013082P06AtanH4 : Rat := ((13265866693048641879390695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G013082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P06AtanP1 : Rat := ((3590813634697671375249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G013082P06AtanP2 : Rat := ((12893942559130701729078024037573830969812001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G013082P06AtanP3 : Rat := ((46299744746335109594371070141164127771129989909703840140654563249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G013082P06AtanP4 : Rat := ((166253754718161989655205126881380453686897416941956791258269454880051455602977283624001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G013082P06AtanP5 : Rat := ((596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G013082P06AtanP6 : Rat := ((2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G013082P06AtanH6_exact : hsum (-q11EdgeS005G013082P06AtanDown ^ 2) 6 0 = q11EdgeS005G013082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge8 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (-3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P06AtanH5_exact : hsum (-q11EdgeS005G013082P06AtanDown ^ 2) 5 1 = q11EdgeS005G013082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge8 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (-3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3590813634697671375249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH6)) = q11EdgeS005G013082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P06AtanDown ^ 2) 5 0 q11EdgeS005G013082P06AtanH6 q11EdgeS005G013082P06AtanH5 q11EdgeS005G013082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8e7dc4389a5d3fd : q11EdgeS005G013082P06AtanH4 = N3.frac (13265866693048641879390695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanH4_exact : hsum (-q11EdgeS005G013082P06AtanDown ^ 2) 4 2 = q11EdgeS005G013082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge8 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (-3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P06AtanH4 = N3.frac (13265866693048641879390695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8e7dc4389a5d3fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3590813634697671375249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3590813634697671375249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH5) = N3.frac (-3590813634697671375249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3590813634697671375249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265866693048641879390695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH5)) = N3.frac (13265866693048641879390695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265866693048641879390695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265866693048641879390695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH5)) = q11EdgeS005G013082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P06AtanDown ^ 2) 4 1 q11EdgeS005G013082P06AtanH5 q11EdgeS005G013082P06AtanH4 q11EdgeS005G013082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f92ec552cc7486d8 : q11EdgeS005G013082P06AtanH3 = N3.frac (16039468367864113722216404216920194013415728266471) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanH3_exact : hsum (-q11EdgeS005G013082P06AtanDown ^ 2) 3 3 = q11EdgeS005G013082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge8 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (-3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P06AtanH3 = N3.frac (16039468367864113722216404216920194013415728266471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f92ec552cc7486d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P06AtanH4 = N3.frac (13265866693048641879390695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b8e7dc4389a5d3fd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3590813634697671375249 : Int) * (13265866693048641879390695 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5292806110831196860589848994131314685647100895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH4) = N3.frac (-5292806110831196860589848994131314685647100895) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5292806110831196860589848994131314685647100895 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16039468367864113722216404216920194013415728266471 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH4)) = N3.frac (16039468367864113722216404216920194013415728266471) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16039468367864113722216404216920194013415728266471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16039468367864113722216404216920194013415728266471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH4)) = q11EdgeS005G013082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P06AtanDown ^ 2) 3 2 q11EdgeS005G013082P06AtanH4 q11EdgeS005G013082P06AtanH3 q11EdgeS005G013082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a910c12bbdd1fe00 : q11EdgeS005G013082P06AtanH2 = N3.frac (135759250279392451053076248844115198832477736206213145276557428973001841357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanH2_exact : hsum (-q11EdgeS005G013082P06AtanDown ^ 2) 2 4 = q11EdgeS005G013082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge8 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (-3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P06AtanH2 = N3.frac (135759250279392451053076248844115198832477736206213145276557428973001841357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a910c12bbdd1fe00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P06AtanH3 = N3.frac (16039468367864113722216404216920194013415728266471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f92ec552cc7486d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3590813634697671375249 : Int) * (16039468367864113722216404216920194013415728266471 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-57594741708628464967531742617905377247704770641902899761249705305976279 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH3) = N3.frac (-57594741708628464967531742617905377247704770641902899761249705305976279) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-57594741708628464967531742617905377247704770641902899761249705305976279 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135759250279392451053076248844115198832477736206213145276557428973001841357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH3)) = N3.frac (135759250279392451053076248844115198832477736206213145276557428973001841357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135759250279392451053076248844115198832477736206213145276557428973001841357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135759250279392451053076248844115198832477736206213145276557428973001841357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH3)) = q11EdgeS005G013082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P06AtanDown ^ 2) 2 3 q11EdgeS005G013082P06AtanH3 q11EdgeS005G013082P06AtanH2 q11EdgeS005G013082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5b1a0d545976252 : q11EdgeS005G013082P06AtanH1 = N3.frac (820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanH1_exact : hsum (-q11EdgeS005G013082P06AtanDown ^ 2) 1 5 = q11EdgeS005G013082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge8 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (-3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P06AtanH1 = N3.frac (820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5b1a0d545976252
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P06AtanH2 = N3.frac (135759250279392451053076248844115198832477736206213145276557428973001841357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a910c12bbdd1fe00
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3590813634697671375249 : Int) * (135759250279392451053076248844115198832477736206213145276557428973001841357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-487486166939576065323260770801414221457413934560763418954248081463759279763742493689347514372893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH2) = N3.frac (-487486166939576065323260770801414221457413934560763418954248081463759279763742493689347514372893) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-487486166939576065323260770801414221457413934560763418954248081463759279763742493689347514372893 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH2)) = N3.frac (820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH2)) = q11EdgeS005G013082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P06AtanDown ^ 2) 1 4 q11EdgeS005G013082P06AtanH2 q11EdgeS005G013082P06AtanH1 q11EdgeS005G013082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9424480d8ad1ee6f : q11EdgeS005G013082P06AtanH0 = N3.frac (993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanH0_exact : hsum (-q11EdgeS005G013082P06AtanDown ^ 2) 0 6 = q11EdgeS005G013082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge8 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (-3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P06AtanH0 = N3.frac (993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9424480d8ad1ee6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P06AtanH1 = N3.frac (820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5b1a0d545976252
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3590813634697671375249 : Int) * (820892550328731653526113574562873321457668999303629026172748274767163316586255384277772360927463081 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-982557387447384679309479319442094183534836576918984001647081276763454705535094375739950334215635910652290371617981560723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH1) = N3.frac (-982557387447384679309479319442094183534836576918984001647081276763454705535094375739950334215635910652290371617981560723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-982557387447384679309479319442094183534836576918984001647081276763454705535094375739950334215635910652290371617981560723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH1)) = N3.frac (993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P06AtanDown ^ 2)) * q11EdgeS005G013082P06AtanH1)) = q11EdgeS005G013082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P06AtanDown ^ 2) 0 5 q11EdgeS005G013082P06AtanH1 q11EdgeS005G013082P06AtanH0 q11EdgeS005G013082P06AtanH1_exact hBridge33
theorem q11EdgeS005G013082P06AtanP0_exact : (q11EdgeS005G013082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4fd2c12f18d9094 : q11EdgeS005G013082P06AtanP1 = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanP1_exact : (q11EdgeS005G013082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P06AtanP1 = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4fd2c12f18d9094
  have hBridge2 : q11EdgeS005G013082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge10 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3590813634697671375249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P06AtanP0 * (q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3590813634697671375249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3590813634697671375249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P06AtanP0 * (q11EdgeS005G013082P06AtanDown ^ 2)) = q11EdgeS005G013082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06AtanDown ^ 2) 0 q11EdgeS005G013082P06AtanP0 q11EdgeS005G013082P06AtanP1 q11EdgeS005G013082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a0e3e1fdac3276b : q11EdgeS005G013082P06AtanP2 = N3.frac (12893942559130701729078024037573830969812001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanP2_exact : (q11EdgeS005G013082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P06AtanP2 = N3.frac (12893942559130701729078024037573830969812001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a0e3e1fdac3276b
  have hBridge2 : q11EdgeS005G013082P06AtanP1 = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4fd2c12f18d9094
  have hBridge3 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge10 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3590813634697671375249 : Int) * (3590813634697671375249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12893942559130701729078024037573830969812001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P06AtanP1 * (q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (12893942559130701729078024037573830969812001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12893942559130701729078024037573830969812001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12893942559130701729078024037573830969812001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P06AtanP1 * (q11EdgeS005G013082P06AtanDown ^ 2)) = q11EdgeS005G013082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06AtanDown ^ 2) 1 q11EdgeS005G013082P06AtanP1 q11EdgeS005G013082P06AtanP2 q11EdgeS005G013082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_32b922147551d7b1 : q11EdgeS005G013082P06AtanP3 = N3.frac (46299744746335109594371070141164127771129989909703840140654563249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanP3_exact : (q11EdgeS005G013082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P06AtanP3 = N3.frac (46299744746335109594371070141164127771129989909703840140654563249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_32b922147551d7b1
  have hBridge2 : q11EdgeS005G013082P06AtanP2 = N3.frac (12893942559130701729078024037573830969812001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a0e3e1fdac3276b
  have hBridge3 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge10 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12893942559130701729078024037573830969812001 : Int) * (3590813634697671375249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (46299744746335109594371070141164127771129989909703840140654563249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P06AtanP2 * (q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (46299744746335109594371070141164127771129989909703840140654563249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46299744746335109594371070141164127771129989909703840140654563249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (46299744746335109594371070141164127771129989909703840140654563249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P06AtanP2 * (q11EdgeS005G013082P06AtanDown ^ 2)) = q11EdgeS005G013082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06AtanDown ^ 2) 2 q11EdgeS005G013082P06AtanP2 q11EdgeS005G013082P06AtanP3 q11EdgeS005G013082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a8e353667cd72e74 : q11EdgeS005G013082P06AtanP4 = N3.frac (166253754718161989655205126881380453686897416941956791258269454880051455602977283624001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanP4_exact : (q11EdgeS005G013082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P06AtanP4 = N3.frac (166253754718161989655205126881380453686897416941956791258269454880051455602977283624001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8e353667cd72e74
  have hBridge2 : q11EdgeS005G013082P06AtanP3 = N3.frac (46299744746335109594371070141164127771129989909703840140654563249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_32b922147551d7b1
  have hBridge3 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge10 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46299744746335109594371070141164127771129989909703840140654563249 : Int) * (3590813634697671375249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (166253754718161989655205126881380453686897416941956791258269454880051455602977283624001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P06AtanP3 * (q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (166253754718161989655205126881380453686897416941956791258269454880051455602977283624001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166253754718161989655205126881380453686897416941956791258269454880051455602977283624001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (166253754718161989655205126881380453686897416941956791258269454880051455602977283624001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P06AtanP3 * (q11EdgeS005G013082P06AtanDown ^ 2)) = q11EdgeS005G013082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06AtanDown ^ 2) 3 q11EdgeS005G013082P06AtanP3 q11EdgeS005G013082P06AtanP4 q11EdgeS005G013082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_75b1c412fa0ede36 : q11EdgeS005G013082P06AtanP5 = N3.frac (596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanP5_exact : (q11EdgeS005G013082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P06AtanP5 = N3.frac (596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75b1c412fa0ede36
  have hBridge2 : q11EdgeS005G013082P06AtanP4 = N3.frac (166253754718161989655205126881380453686897416941956791258269454880051455602977283624001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8e353667cd72e74
  have hBridge3 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge10 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166253754718161989655205126881380453686897416941956791258269454880051455602977283624001 : Int) * (3590813634697671375249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P06AtanP4 * (q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P06AtanP4 * (q11EdgeS005G013082P06AtanDown ^ 2)) = q11EdgeS005G013082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06AtanDown ^ 2) 4 q11EdgeS005G013082P06AtanP4 q11EdgeS005G013082P06AtanP5 q11EdgeS005G013082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4af8bfd51f5a1e54 : q11EdgeS005G013082P06AtanP6 = N3.frac (2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanP6_exact : (q11EdgeS005G013082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P06AtanP6 = N3.frac (2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4af8bfd51f5a1e54
  have hBridge2 : q11EdgeS005G013082P06AtanP5 = N3.frac (596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75b1c412fa0ede36
  have hBridge3 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59923398057 : Int) * (-59923398057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3590813634697671375249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P06AtanDown ^ 2) = (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanDown) := pow_two q11EdgeS005G013082P06AtanDown
  have hBridge10 : (q11EdgeS005G013082P06AtanDown ^ 2) = N3.frac (3590813634697671375249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (596986249261658385569007526392665906042545051529886306018966720395328673130691574395761148434497104293751249 : Int) * (3590813634697671375249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P06AtanP5 * (q11EdgeS005G013082P06AtanDown ^ 2)) = N3.frac (2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P06AtanP5 * (q11EdgeS005G013082P06AtanDown ^ 2)) = q11EdgeS005G013082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P06AtanDown ^ 2) 5 q11EdgeS005G013082P06AtanP5 q11EdgeS005G013082P06AtanP6 q11EdgeS005G013082P06AtanP5_exact hBridge19
def q11EdgeS005G013082P06AtanSeries : QI := ⟨((-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337 : Rat) / (5005 * 2 ^ 520)), ((-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G013082P06AtanShifted : QI := ⟨((312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Rat) / (477313995361328125 * 2 ^ 520)), ((312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G013082P06AtanPositive : QI := ⟨((312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Rat) / (477313995361328125 * 2 ^ 520)), ((312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G013082P06AtanValue : QI := ⟨((-104746357143 : Rat) / 549755813888), ((-52373178571 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c5626e03d0444f15 : q11EdgeS005G013082P06AtanSeries.lo = N3.frac (-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2c65673f702938c : q11EdgeS005G013082P06AtanSeries.hi = N3.frac (-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanSeries_exact : atser q11EdgeS005G013082P06AtanRatio = q11EdgeS005G013082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P06AtanRatio q11EdgeS005G013082P06AtanDown q11EdgeS005G013082P06AtanUp q11EdgeS005G013082P06AtanH0 q11EdgeS005G013082P06AtanP6 q11EdgeS005G013082P06AtanSeries
    q11EdgeS005G013082P06AtanDown_exact q11EdgeS005G013082P06AtanUp_exact q11EdgeS005G013082P06AtanH0_exact q11EdgeS005G013082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P06AtanDown = N3.frac (-59923398057) (1099511627776) := by simp only [q11EdgeS005G013082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P06AtanUp = N3.frac (-7490424757) (137438953472) := by simp only [q11EdgeS005G013082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P06AtanH0 = N3.frac (993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9424480d8ad1ee6f
  have hBridge7 : q11EdgeS005G013082P06AtanP6 = N3.frac (2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4af8bfd51f5a1e54
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-59923398057 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-59923398057 : Int) * (993183645676012422338219401901717477433401893662332068438156770991385879770948765556673510678637429192170430837889803389037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-59514938943546139240249919904757079192195656381585510083935834475486606591603706863005317973183630875861580674884058726382731780901109 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanH0) = N3.frac (-59514938943546139240249919904757079192195656381585510083935834475486606591603706863005317973183630875861580674884058726382731780901109) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G013082P06AtanDown) = N3.frac (59923398057) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59923398057) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59923398057 : Int) * (2143666363575785581878744590325762149354936641748845331327697312732677047484988981527676428625237634655941144060058482766941436001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (128455772805953485309401377993526036577699754161530863409275658380089421147670485472341974594806264057705099415474865577542906429895113250057 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G013082P06AtanDown) * q11EdgeS005G013082P06AtanP6) = N3.frac (128455772805953485309401377993526036577699754161530863409275658380089421147670485472341974594806264057705099415474865577542906429895113250057) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (128455772805953485309401377993526036577699754161530863409275658380089421147670485472341974594806264057705099415474865577542906429895113250057 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (128455772805953485309401377993526036577699754161530863409275658380089421147670485472341974594806264057705099415474865577542906429895113250057 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G013082P06AtanDown) * q11EdgeS005G013082P06AtanP6) / (13 : Rat)) = N3.frac (128455772805953485309401377993526036577699754161530863409275658380089421147670485472341974594806264057705099415474865577542906429895113250057) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-59514938943546139240249919904757079192195656381585510083935834475486606591603706863005317973183630875861580674884058726382731780901109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (128455772805953485309401377993526036577699754161530863409275658380089421147670485472341974594806264057705099415474865577542906429895113250057 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanH0) - (((-q11EdgeS005G013082P06AtanDown) * q11EdgeS005G013082P06AtanP6) / (13 : Rat))) = N3.frac (-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-59514938943546139240249919904757079192195656381585510083935834475486606591603706863005317973183630875861580674884058726382731780901109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (128455772805953485309401377993526036577699754161530863409275658380089421147670485472341974594806264057705099415474865577542906429895113250057 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-935338902441334626905803538421743902574364858395812831333194163772405507455713416974183411516719403605283298791406628936509286096661836939584592270408036867447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanH0) + (((-q11EdgeS005G013082P06AtanDown) * q11EdgeS005G013082P06AtanP6) / (13 : Rat))) = N3.frac (-935338902441334626905803538421743902574364858395812831333194163772405507455713416974183411516719403605283298791406628936509286096661836939584592270408036867447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-7490424757 : Int) * 1099511627776 - (-59923398057 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G013082P06AtanUp - q11EdgeS005G013082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-935338902441334626905803538421743902574364858395812831333194163772405507455713416974183411516719403605283298791406628936509286096661836939584592270408036867447 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanH0) + (((-q11EdgeS005G013082P06AtanDown) * q11EdgeS005G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P06AtanUp - q11EdgeS005G013082P06AtanDown)) = N3.frac (-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G013082P06AtanSeries.lo = N3.frac (-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5626e03d0444f15
  have hBridge53 : q11EdgeS005G013082P06AtanSeries.hi = N3.frac (-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2c65673f702938c
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanH0) - (((-q11EdgeS005G013082P06AtanDown) * q11EdgeS005G013082P06AtanP6) / (13 : Rat))) = q11EdgeS005G013082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G013082P06AtanDown * q11EdgeS005G013082P06AtanH0) + (((-q11EdgeS005G013082P06AtanDown) * q11EdgeS005G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P06AtanUp - q11EdgeS005G013082P06AtanDown)) = q11EdgeS005G013082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6b2e5e8f49edd257 : q11EdgeS005G013082P06AtanShifted.lo = N3.frac (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_477cce19c42a2282 : q11EdgeS005G013082P06AtanShifted.hi = N3.frac (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanShifted_exact : atanS q11EdgeS005G013082P06AtanReduced = q11EdgeS005G013082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P06AtanReduced q11EdgeS005G013082P06AtanRatio q11EdgeS005G013082P06AtanIndex q11EdgeS005G013082P06AtanSeries q11EdgeS005G013082P06AtanShifted
    q11EdgeS005G013082P06AtanIndex_exact q11EdgeS005G013082P06AtanRatio_exact q11EdgeS005G013082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P06AtanSeries.lo = N3.frac (-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5626e03d0444f15
  have hBridge9 : q11EdgeS005G013082P06AtanSeries.hi = N3.frac (-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2c65673f702938c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-935338902441334725816748599005927590813425913410860996162004868151170332597970369643037695222993217308603736792229953369435836012308331647622543289645239411337 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G013082P06AtanSeries.lo) = N3.frac (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-935338902425710275411471997303679008439250061035541097629155983162355426872788431421390484588017271559450521475751695146246645949070119821309754402450054536567 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G013082P06AtanSeries.hi) = N3.frac (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082P06AtanShifted.lo = N3.frac (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b2e5e8f49edd257
  have hBridge21 : q11EdgeS005G013082P06AtanShifted.hi = N3.frac (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_477cce19c42a2282
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G013082P06AtanSeries.lo) = q11EdgeS005G013082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G013082P06AtanSeries.hi) = q11EdgeS005G013082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_08e3df94c8747fcf : q11EdgeS005G013082P06AtanPositive.lo = N3.frac (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ae69131d1076fd1 : q11EdgeS005G013082P06AtanPositive.hi = N3.frac (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P06AtanPositive_exact : atanP q11EdgeS005G013082P06AtanMagnitude = q11EdgeS005G013082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P06AtanMagnitude q11EdgeS005G013082P06AtanReduced q11EdgeS005G013082P06AtanShifted q11EdgeS005G013082P06AtanPositive
    q11EdgeS005G013082P06AtanReduced_exact q11EdgeS005G013082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P06AtanMagnitude = N3.frac (45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (45352051596379595319 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P06AtanShifted.lo = N3.frac (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b2e5e8f49edd257
  have hBridge10 : q11EdgeS005G013082P06AtanShifted.hi = N3.frac (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_477cce19c42a2282
  have hBridge11 : q11EdgeS005G013082P06AtanPositive.lo = N3.frac (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08e3df94c8747fcf
  have hBridge12 : q11EdgeS005G013082P06AtanPositive.hi = N3.frac (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ae69131d1076fd1
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P06AtanShifted.lo = q11EdgeS005G013082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P06AtanShifted.hi = q11EdgeS005G013082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P06AtanValue_exact : atanI q11EdgeS005G013082P06AtanArgument = q11EdgeS005G013082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P06AtanArgument q11EdgeS005G013082P06AtanMagnitude q11EdgeS005G013082P06AtanPositive q11EdgeS005G013082P06AtanValue
    q11EdgeS005G013082P06AtanMagnitude_exact q11EdgeS005G013082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P06AtanArgument = N3.frac (-45352051596379595319) (235140544831250000000) := by simp only [q11EdgeS005G013082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-45352051596379595319 : Int) * 1 < (0 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P06AtanPositive.lo = N3.frac (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08e3df94c8747fcf
  have hBridge10 : q11EdgeS005G013082P06AtanPositive.hi = N3.frac (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ae69131d1076fd1
  have hBridge11 : (-q11EdgeS005G013082P06AtanPositive.hi) = N3.frac (-312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-209492714286 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1064525618279950832567597431749015808301485535009465120674925006808575421934045758678713186132112653477170945903054855572358914896813147545947040371393443385821494824023359488 rfl
  have hInt14 : (-312155514096821077784703172003035896578218599154368936048643252344050332153986920592464235207069147645214231011073947281858613000313781411898143168797966987303777682076705337 : Int) * 1099511627776 < ((-209492714286 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 573806380972068173374004011513197567382943809035088806461462322923539543166493856040363495077002377176847839502788959967754322004402491677243887687089244614178505175976640511 rfl
  have hBridge15 : (rdn (-q11EdgeS005G013082P06AtanPositive.hi)) = N3.frac (-209492714286) 1099511627776 := root129_rdn_cert (-209492714286 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G013082P06AtanPositive.lo) = N3.frac (-312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-209492714284 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1064535993446993783949888602999863527602334255945819888477870375432383124651260232439417720460893594624298568366750521242576331209038579797953765028551526342658318039215243263 rfl
  have hInt19 : (-312155514095331014075478956114897861376415366401118597343076616385757166060236803497006123037051789409852499832982055204331513571969763093646668365146751750921108899690208711 : Int) * 1099511627776 ≤ (-209492714284 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 573796005805025221991712840262349848082095088098734038658516954299731840449279382279658960748221436029720217039093294297536905692177059425237163029931161657341681960784756736 rfl
  have hBridge20 : (rup (-q11EdgeS005G013082P06AtanPositive.lo)) = N3.frac (-209492714284) 1099511627776 := root129_rup_cert (-209492714284 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G013082P06AtanValue.lo = N3.frac (-104746357143) (549755813888) := by simp only [q11EdgeS005G013082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G013082P06AtanValue.hi = N3.frac (-52373178571) (274877906944) := by simp only [q11EdgeS005G013082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-209492714286 : Int) * 549755813888 = (-104746357143 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G013082P06AtanPositive.hi)) = q11EdgeS005G013082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-209492714284 : Int) * 274877906944 = (-52373178571 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G013082P06AtanPositive.lo)) = q11EdgeS005G013082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G013082P06 : EV := ⟨⟨((-12243899675 : Rat) / 549755813888), ((-12243899673 : Rat) / 549755813888)⟩, ⟨((256781147769 : Rat) / 2199023255552), ((128390573887 : Rat) / 1099511627776)⟩, ⟨((-104746357143 : Rat) / 549755813888), ((-52373178571 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G013082P06AtU_exact : edge q11EdgeS005G013082P06U q11EdgeS005G013082Y = q11EdgeS005G013082P06 := by
  refine q11Edge082_exact q11EdgeS005G013082P06U q11EdgeS005G013082Y q11EdgeS005G013082P06LogArgument q11EdgeS005G013082P06AtanArgument q11EdgeS005G013082P06LogValue q11EdgeS005G013082P06AtanValue q11EdgeS005G013082P06
    q11EdgeS005G013082P06LogArgument_exact q11EdgeS005G013082P06AtanArgument_exact q11EdgeS005G013082P06LogValue_exact q11EdgeS005G013082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P06U = N3.frac (-45352051596379595319) (213081574157867845000) := by simp only [q11EdgeS005G013082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (213081574157867845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-45352051596379595319 : Int) * 1 < (0 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G013082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P06LogValue.lo = N3.frac (256781147769) (1099511627776) := by simp only [q11EdgeS005G013082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P06LogValue.hi = N3.frac (128390573887) (549755813888) := by simp only [q11EdgeS005G013082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (256781147769 : Int) * (2199023255552 : Int) = (256781147769 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.lo) = N3.frac (256781147769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (128390573887 : Int) * (1099511627776 : Int) = (128390573887 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.hi) = N3.frac (128390573887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P06AtanValue.lo = N3.frac (-104746357143) (549755813888) := by simp only [q11EdgeS005G013082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P06AtanValue.hi = N3.frac (-52373178571) (274877906944) := by simp only [q11EdgeS005G013082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((128390573887 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-971121053889 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.hi) - (1 : Rat)) = N3.frac (-971121053889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-45352051596379595319 : Int) * (-971121053889 : Int) * (234285668451389730653439262720000 : Int) = (44042332142304457463082611145591 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.hi) - (1 : Rat))) = N3.frac (44042332142304457463082611145591) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (-104746357143 : Int) * (1464285427821185816583995392 : Int) = (-307876443596171439588984375 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P06AtanValue.lo) = N3.frac (-307876443596171439588984375) (1464285427821185816583995392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((44042332142304457463082611145591 : Int) * 1464285427821185816583995392 + (-307876443596171439588984375 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (-5217898833082972871154888854409 : Int) * 234285668451389730653439262720000 * 1464285427821185816583995392 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P06AtanValue.lo)) = N3.frac (-5217898833082972871154888854409) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((256781147769 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1942242107783 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1942242107783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-45352051596379595319 : Int) * (-1942242107783 : Int) * (468571336902779461306878525440000 : Int) = (88084664284835675184147120267777 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.lo) - (1 : Rat))) = N3.frac (88084664284835675184147120267777) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (732142713910592908291997696 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (-52373178571 : Int) * (732142713910592908291997696 : Int) = (-153938221796616091389296875 : Int) * 42616314831573569 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P06AtanValue.hi) = N3.frac (-153938221796616091389296875) (732142713910592908291997696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (732142713910592908291997696 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((88084664284835675184147120267777 : Int) * 732142713910592908291997696 + (-153938221796616091389296875 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (-10435797664998623305002879732223 : Int) * 468571336902779461306878525440000 * 732142713910592908291997696 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P06AtanValue.hi)) = N3.frac (-10435797664998623305002879732223) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt79 : (-24487799350 : Int) * 234285668451389730653439262720000 ≤ (-5217898833082972871154888854409 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-5217898833082972871154888854409 : Int) * 1099511627776 < ((-24487799350 : Int)+1) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P06AtanValue.lo))) = N3.frac (-24487799350) 1099511627776 := root129_rdn_cert (-24487799350 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt83 : ((-24487799346 : Int)-1) * 468571336902779461306878525440000 < (-10435797664998623305002879732223 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-10435797664998623305002879732223 : Int) * 1099511627776 ≤ (-24487799346 : Int) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P06AtanValue.hi))) = N3.frac (-24487799346) 1099511627776 := root129_rup_cert (-24487799346 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P06.g.lo = N3.frac (-12243899675) (549755813888) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-24487799350 : Int) * 549755813888 = (-12243899675 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P06AtanValue.lo))) = q11EdgeS005G013082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P06.g.hi = N3.frac (-12243899673) (549755813888) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-24487799346 : Int) * 549755813888 = (-12243899673 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P06AtanValue.hi))) = q11EdgeS005G013082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P06.l.lo = N3.frac (256781147769) (2199023255552) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (256781147769 : Int) * 2199023255552 = (256781147769 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.lo) = q11EdgeS005G013082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P06.l.hi = N3.frac (128390573887) (1099511627776) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (128390573887 : Int) * 1099511627776 = (128390573887 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P06LogValue.hi) = q11EdgeS005G013082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P06.a.lo = N3.frac (-104746357143) (549755813888) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-104746357143 : Int) * 549755813888 = (-104746357143 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P06AtanValue.lo = q11EdgeS005G013082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P06.a.hi = N3.frac (-52373178571) (274877906944) := by simp only [q11EdgeS005G013082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-52373178571 : Int) * 274877906944 = (-52373178571 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P06AtanValue.hi = q11EdgeS005G013082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P06_exact : edge (q11EdgeS005G013082X - pinnedEdge 6) q11EdgeS005G013082Y = q11EdgeS005G013082P06 := by
  rw [q11EdgeS005G013082P06U_exact]
  exact q11EdgeS005G013082P06AtU_exact

end Li2Lean.P0.Q11Data
end
