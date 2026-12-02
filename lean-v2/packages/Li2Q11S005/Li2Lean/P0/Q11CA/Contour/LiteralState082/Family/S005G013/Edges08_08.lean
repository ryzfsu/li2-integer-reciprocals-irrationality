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

def q11EdgeS005G013082P08U : Rat := ((-98622445135846556569 : Rat) / 213081574157867845000)
def q11EdgeS005G013082P08LogArgument : Rat := ((65017462508110155216762031841654517051761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082P08AtanArgument : Rat := ((-98622445135846556569 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082P08U_exact : q11EdgeS005G013082X - pinnedEdge 8 = q11EdgeS005G013082P08U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (40 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (-98622445135846556569 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 8) = N3.frac (-98622445135846556569) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P08U = N3.frac (-98622445135846556569) (213081574157867845000) := by simp only [q11EdgeS005G013082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-98622445135846556569 : Int) * 213081574157867845000 = (-98622445135846556569 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 8) = q11EdgeS005G013082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P08LogArgument_exact : q11EdgeS005G013082P08U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P08LogArgument := by
  have hBridge1 : q11EdgeS005G013082P08U = N3.frac (-98622445135846556569) (213081574157867845000) := by simp only [q11EdgeS005G013082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-98622445135846556569 : Int) * (-98622445135846556569 : Int) * (45403757245594933818098316484944025000000 : Int) = (9726386684573064125785469341654517051761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P08U * q11EdgeS005G013082P08U) = N3.frac (9726386684573064125785469341654517051761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08U ^ 2) = (q11EdgeS005G013082P08U * q11EdgeS005G013082P08U) := pow_two q11EdgeS005G013082P08U
  have hBridge8 : (q11EdgeS005G013082P08U ^ 2) = N3.frac (9726386684573064125785469341654517051761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9726386684573064125785469341654517051761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (65017462508110155216762031841654517051761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P08U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (65017462508110155216762031841654517051761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P08LogArgument = N3.frac (65017462508110155216762031841654517051761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65017462508110155216762031841654517051761 : Int) * 45403757245594933818098316484944025000000 = (65017462508110155216762031841654517051761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P08U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P08AtanArgument_exact : q11EdgeS005G013082P08U / q11EdgeS005G013082Y = q11EdgeS005G013082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P08U = N3.frac (-98622445135846556569) (213081574157867845000) := by simp only [q11EdgeS005G013082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-98622445135846556569 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (-98622445135846556569 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P08U / q11EdgeS005G013082Y) = N3.frac (-98622445135846556569) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P08AtanArgument = N3.frac (-98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-98622445135846556569 : Int) * 235140544831250000000 = (-98622445135846556569 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P08U / q11EdgeS005G013082Y) = q11EdgeS005G013082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P08LogK : Int := 1
def q11EdgeS005G013082P08LogDown : Rat := ((393620816717 : Rat) / 549755813888)
def q11EdgeS005G013082P08LogUp : Rat := ((787241633435 : Rat) / 1099511627776)
def q11EdgeS005G013082P08LogY : Rat := ((-156134997171 : Rat) / 943376630605)
theorem q11EdgeS005G013082P08LogK_exact : logRed q11EdgeS005G013082P08LogArgument = q11EdgeS005G013082P08LogK := by
  have hBridge1 : q11EdgeS005G013082P08LogArgument = N3.frac (65017462508110155216762031841654517051761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (20236718547513949782311776556801089429841 : Int) * 65017462508110155216762031841654517051761 + (-28978661002285632347630567662430216857911 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P08LogArgument.num = (65017462508110155216762031841654517051761 : Int) ∧ q11EdgeS005G013082P08LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (20236718547513949782311776556801089429841) (-28978661002285632347630567662430216857911) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 65017462508110155216762031841654517051761 := by decide +kernel
  have hInt6 : (65017462508110155216762031841654517051761 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 65017462508110155216762031841654517051761 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (65017462508110155216762031841654517051761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (65017462508110155216762031841654517051761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P08LogArgument / pow2z (0 : Int)) = N3.frac (65017462508110155216762031841654517051761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 45403757245594933818098316484944025000000 < (65017462508110155216762031841654517051761 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 65017462508110155216762031841654517051761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G013082P08LogDown_exact : rdn (q11EdgeS005G013082P08LogArgument / pow2z q11EdgeS005G013082P08LogK) = q11EdgeS005G013082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogArgument = N3.frac (65017462508110155216762031841654517051761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90807514491189867636196632969888050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65017462508110155216762031841654517051761 : Int) * 1 * (90807514491189867636196632969888050000000 : Int) = (65017462508110155216762031841654517051761 : Int) * 45403757245594933818098316484944025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P08LogArgument / pow2z q11EdgeS005G013082P08LogK) = N3.frac (65017462508110155216762031841654517051761) (90807514491189867636196632969888050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90807514491189867636196632969888050000000 : Nat) := by decide +kernel
  have hInt17 : (787241633434 : Int) * 90807514491189867636196632969888050000000 ≤ (65017462508110155216762031841654517051761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (65017462508110155216762031841654517051761 : Int) * 1099511627776 < ((787241633434 : Int)+1) * 90807514491189867636196632969888050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P08LogArgument / pow2z q11EdgeS005G013082P08LogK)) = N3.frac (787241633434) 1099511627776 := root129_rdn_cert (787241633434 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P08LogDown = N3.frac (393620816717) (549755813888) := by simp only [q11EdgeS005G013082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (787241633434 : Int) * 549755813888 = (393620816717 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P08LogArgument / pow2z q11EdgeS005G013082P08LogK)) = q11EdgeS005G013082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P08LogUp_exact : rup (q11EdgeS005G013082P08LogArgument / pow2z q11EdgeS005G013082P08LogK) = q11EdgeS005G013082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G013082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogArgument = N3.frac (65017462508110155216762031841654517051761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90807514491189867636196632969888050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65017462508110155216762031841654517051761 : Int) * 1 * (90807514491189867636196632969888050000000 : Int) = (65017462508110155216762031841654517051761 : Int) * 45403757245594933818098316484944025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P08LogArgument / pow2z q11EdgeS005G013082P08LogK) = N3.frac (65017462508110155216762031841654517051761) (90807514491189867636196632969888050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90807514491189867636196632969888050000000 : Nat) := by decide +kernel
  have hInt17 : ((787241633435 : Int)-1) * 90807514491189867636196632969888050000000 < (65017462508110155216762031841654517051761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (65017462508110155216762031841654517051761 : Int) * 1099511627776 ≤ (787241633435 : Int) * 90807514491189867636196632969888050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P08LogArgument / pow2z q11EdgeS005G013082P08LogK)) = N3.frac (787241633435) 1099511627776 := root129_rup_cert (787241633435 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P08LogUp = N3.frac (787241633435) (1099511627776) := by simp only [q11EdgeS005G013082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (787241633435 : Int) * 1099511627776 = (787241633435 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P08LogArgument / pow2z q11EdgeS005G013082P08LogK)) = q11EdgeS005G013082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P08LogY_exact : logCoordinate q11EdgeS005G013082P08LogDown = q11EdgeS005G013082P08LogY := by
  have hBridge1 : q11EdgeS005G013082P08LogDown = N3.frac (393620816717) (549755813888) := by simp only [q11EdgeS005G013082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((393620816717 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-156134997171 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P08LogDown - (1 : Rat)) = N3.frac (-156134997171) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((393620816717 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (943376630605 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P08LogDown + (1 : Rat)) = N3.frac (943376630605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-156134997171 : Int) * 549755813888 * (943376630605 : Int) = (-156134997171 : Int) * 549755813888 * (943376630605 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P08LogDown - (1 : Rat)) / (q11EdgeS005G013082P08LogDown + (1 : Rat))) = N3.frac (-156134997171) (943376630605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P08LogDown = ((q11EdgeS005G013082P08LogDown - (1 : Rat)) / (q11EdgeS005G013082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P08LogDown = N3.frac (-156134997171) (943376630605) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-156134997171 : Int) * 943376630605 = (-156134997171 : Int) * 943376630605 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P08LogDown = q11EdgeS005G013082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P08LogH0 : Rat := ((43386557843551075066166310039330523826384822707422788876114665743501018240393694945569315648604481963147615871209062916732 : Rat) / 42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125)
def q11EdgeS005G013082P08LogH1 : Rat := ((49112473535581910682834347202303481247511617084138081224453694275219934931921206397951204341066381 : Rat) / 144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375)
def q11EdgeS005G013082P08LogH2 : Rat := ((11072055593264892650258340521586185471998758242835498564454402986509013472 : Rat) / 54275196839438801284285459241735965134391079956375685737440406575304953125)
def q11EdgeS005G013082P08LogH3 : Rat := ((8902083958929501193575287396485391978901262857767 : Rat) / 60986144697049421310548521736842650809059076148125)
def q11EdgeS005G013082P08LogH4 : Rat := ((10008957374962362451355444 : Rat) / 88105987249992619643936475)
def q11EdgeS005G013082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P08LogP1 : Rat := ((24378137341588178003241 : Rat) / 889959467171642622666025)
def q11EdgeS005G013082P08LogP2 : Rat := ((594293580245335918569274435607858569806504081 : Rat) / 792027853208434042994136645933021439078689300625)
def q11EdgeS005G013082P08LogP3 : Rat := ((14487770520444953908929811097456009444716769765371708203097297726521 : Rat) / 704872686226477938756954016126441105641442596836047866720005280198765625)
def q11EdgeS005G013082P08LogP4 : Rat := ((353184859520819522758434877619977147999619558676137395308266096960147064789089010669654561 : Rat) / 627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625)
def q11EdgeS005G013082P08LogP5 : Rat := ((8609989012368065340127109327788316901925059374479151731660700074835474383558352900900006702184155864960208432201 : Rat) / 558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625)
def q11EdgeS005G013082P08LogP6 : Rat := ((209895494653073850649302147914855959887912562710734723907504040376459830512201747900400483263324022244044804810301679551112155306763441 : Rat) / 496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625)
theorem q11EdgeS005G013082P08LogH6_exact : hsum (q11EdgeS005G013082P08LogY ^ 2) 6 0 = q11EdgeS005G013082P08LogH6 := by
  have hBridge1 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge8 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P08LogH5_exact : hsum (q11EdgeS005G013082P08LogY ^ 2) 5 1 = q11EdgeS005G013082P08LogH5 := by
  have hBridge1 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge8 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24378137341588178003241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 889959467171642622666025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH6)) = q11EdgeS005G013082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 5 0 q11EdgeS005G013082P08LogH6 q11EdgeS005G013082P08LogH5 q11EdgeS005G013082P08LogH6_exact hBridge32
theorem q11EdgeS005G013082P08LogH4_exact : hsum (q11EdgeS005G013082P08LogY ^ 2) 4 2 = q11EdgeS005G013082P08LogH4 := by
  have hBridge1 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge8 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogH4 = N3.frac (10008957374962362451355444) (88105987249992619643936475) := by simp only [q11EdgeS005G013082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9789554138888068849326275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24378137341588178003241 : Int) * (1 : Int) * (9789554138888068849326275 : Int) = (24378137341588178003241 : Int) * 889959467171642622666025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH5) = N3.frac (24378137341588178003241) (9789554138888068849326275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9789554138888068849326275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88105987249992619643936475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9789554138888068849326275 + (24378137341588178003241 : Int) * 9) * (88105987249992619643936475 : Int) = (10008957374962362451355444 : Int) * 9 * 9789554138888068849326275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH5)) = N3.frac (10008957374962362451355444) (88105987249992619643936475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88105987249992619643936475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88105987249992619643936475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10008957374962362451355444 : Int) * 88105987249992619643936475 = (10008957374962362451355444 : Int) * 88105987249992619643936475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH5)) = q11EdgeS005G013082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 4 1 q11EdgeS005G013082P08LogH5 q11EdgeS005G013082P08LogH4 q11EdgeS005G013082P08LogH5_exact hBridge32
theorem q11EdgeS005G013082P08LogH3_exact : hsum (q11EdgeS005G013082P08LogY ^ 2) 3 3 = q11EdgeS005G013082P08LogH3 := by
  have hBridge1 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge8 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogH3 = N3.frac (8902083958929501193575287396485391978901262857767) (60986144697049421310548521736842650809059076148125) := by simp only [q11EdgeS005G013082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P08LogH4 = N3.frac (10008957374962362451355444) (88105987249992619643936475) := by simp only [q11EdgeS005G013082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88105987249992619643936475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8712306385292774472935503105263235829865582306875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24378137341588178003241 : Int) * (10008957374962362451355444 : Int) * (8712306385292774472935503105263235829865582306875 : Int) = (27111081948103817234254898746022307005097221556 : Int) * 889959467171642622666025 * 88105987249992619643936475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH4) = N3.frac (27111081948103817234254898746022307005097221556) (8712306385292774472935503105263235829865582306875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8712306385292774472935503105263235829865582306875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (60986144697049421310548521736842650809059076148125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8712306385292774472935503105263235829865582306875 + (27111081948103817234254898746022307005097221556 : Int) * 7) * (60986144697049421310548521736842650809059076148125 : Int) = (8902083958929501193575287396485391978901262857767 : Int) * 7 * 8712306385292774472935503105263235829865582306875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH4)) = N3.frac (8902083958929501193575287396485391978901262857767) (60986144697049421310548521736842650809059076148125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60986144697049421310548521736842650809059076148125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60986144697049421310548521736842650809059076148125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8902083958929501193575287396485391978901262857767 : Int) * 60986144697049421310548521736842650809059076148125 = (8902083958929501193575287396485391978901262857767 : Int) * 60986144697049421310548521736842650809059076148125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH4)) = q11EdgeS005G013082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 3 2 q11EdgeS005G013082P08LogH4 q11EdgeS005G013082P08LogH3 q11EdgeS005G013082P08LogH4_exact hBridge32
theorem q11EdgeS005G013082P08LogH2_exact : hsum (q11EdgeS005G013082P08LogY ^ 2) 2 4 = q11EdgeS005G013082P08LogH2 := by
  have hBridge1 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge8 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogH2 = N3.frac (11072055593264892650258340521586185471998758242835498564454402986509013472) (54275196839438801284285459241735965134391079956375685737440406575304953125) := by simp only [q11EdgeS005G013082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P08LogH3 = N3.frac (8902083958929501193575287396485391978901262857767) (60986144697049421310548521736842650809059076148125) := by simp only [q11EdgeS005G013082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (60986144697049421310548521736842650809059076148125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54275196839438801284285459241735965134391079956375685737440406575304953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24378137341588178003241 : Int) * (8902083958929501193575287396485391978901262857767 : Int) * (54275196839438801284285459241735965134391079956375685737440406575304953125 : Int) = (217016225377132393401248673238992445120542251560361416966321671448022847 : Int) * 889959467171642622666025 * 60986144697049421310548521736842650809059076148125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH3) = N3.frac (217016225377132393401248673238992445120542251560361416966321671448022847) (54275196839438801284285459241735965134391079956375685737440406575304953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54275196839438801284285459241735965134391079956375685737440406575304953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54275196839438801284285459241735965134391079956375685737440406575304953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54275196839438801284285459241735965134391079956375685737440406575304953125 + (217016225377132393401248673238992445120542251560361416966321671448022847 : Int) * 5) * (54275196839438801284285459241735965134391079956375685737440406575304953125 : Int) = (11072055593264892650258340521586185471998758242835498564454402986509013472 : Int) * 5 * 54275196839438801284285459241735965134391079956375685737440406575304953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH3)) = N3.frac (11072055593264892650258340521586185471998758242835498564454402986509013472) (54275196839438801284285459241735965134391079956375685737440406575304953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54275196839438801284285459241735965134391079956375685737440406575304953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54275196839438801284285459241735965134391079956375685737440406575304953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11072055593264892650258340521586185471998758242835498564454402986509013472 : Int) * 54275196839438801284285459241735965134391079956375685737440406575304953125 = (11072055593264892650258340521586185471998758242835498564454402986509013472 : Int) * 54275196839438801284285459241735965134391079956375685737440406575304953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH3)) = q11EdgeS005G013082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 2 3 q11EdgeS005G013082P08LogH3 q11EdgeS005G013082P08LogH2 q11EdgeS005G013082P08LogH3_exact hBridge32
theorem q11EdgeS005G013082P08LogH1_exact : hsum (q11EdgeS005G013082P08LogY ^ 2) 1 5 = q11EdgeS005G013082P08LogH1 := by
  have hBridge1 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge8 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogH1 = N3.frac (49112473535581910682834347202303481247511617084138081224453694275219934931921206397951204341066381) (144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375) := by simp only [q11EdgeS005G013082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P08LogH2 = N3.frac (11072055593264892650258340521586185471998758242835498564454402986509013472) (54275196839438801284285459241735965134391079956375685737440406575304953125) := by simp only [q11EdgeS005G013082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54275196839438801284285459241735965134391079956375685737440406575304953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48302725259862977301317629618584514931825184766375152046408753524989082492195113768279575155078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24378137341588178003241 : Int) * (11072055593264892650258340521586185471998758242835498564454402986509013472 : Int) * (48302725259862977301317629618584514931825184766375152046408753524989082492195113768279575155078125 : Int) = (269916091906311127172239194572988771895477439254309726014980250076950813242030876557209728662752 : Int) * 889959467171642622666025 * 54275196839438801284285459241735965134391079956375685737440406575304953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH2) = N3.frac (269916091906311127172239194572988771895477439254309726014980250076950813242030876557209728662752) (48302725259862977301317629618584514931825184766375152046408753524989082492195113768279575155078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48302725259862977301317629618584514931825184766375152046408753524989082492195113768279575155078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48302725259862977301317629618584514931825184766375152046408753524989082492195113768279575155078125 + (269916091906311127172239194572988771895477439254309726014980250076950813242030876557209728662752 : Int) * 3) * (144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375 : Int) = (49112473535581910682834347202303481247511617084138081224453694275219934931921206397951204341066381 : Int) * 3 * 48302725259862977301317629618584514931825184766375152046408753524989082492195113768279575155078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH2)) = N3.frac (49112473535581910682834347202303481247511617084138081224453694275219934931921206397951204341066381) (144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49112473535581910682834347202303481247511617084138081224453694275219934931921206397951204341066381 : Int) * 144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375 = (49112473535581910682834347202303481247511617084138081224453694275219934931921206397951204341066381 : Int) * 144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH2)) = q11EdgeS005G013082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 1 4 q11EdgeS005G013082P08LogH2 q11EdgeS005G013082P08LogH1 q11EdgeS005G013082P08LogH2_exact hBridge32
theorem q11EdgeS005G013082P08LogH0_exact : hsum (q11EdgeS005G013082P08LogY ^ 2) 0 6 = q11EdgeS005G013082P08LogH0 := by
  have hBridge1 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge8 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P08LogH0 = N3.frac (43386557843551075066166310039330523826384822707422788876114665743501018240393694945569315648604481963147615871209062916732) (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125) := by simp only [q11EdgeS005G013082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P08LogH1 = N3.frac (49112473535581910682834347202303481247511617084138081224453694275219934931921206397951204341066381) (144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375) := by simp only [q11EdgeS005G013082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (24378137341588178003241 : Int) * (49112473535581910682834347202303481247511617084138081224453694275219934931921206397951204341066381 : Int) * (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 : Int) = (399090208345176848533238610346754163535359597348661522444814975348088424330441129531345906964654138606170838704404713607 : Int) * 889959467171642622666025 * 144908175779588931903952888855753544795475554299125456139226260574967247476585341304838725465234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH1) = N3.frac (399090208345176848533238610346754163535359597348661522444814975348088424330441129531345906964654138606170838704404713607) (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 + (399090208345176848533238610346754163535359597348661522444814975348088424330441129531345906964654138606170838704404713607 : Int) * 1) * (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 : Int) = (43386557843551075066166310039330523826384822707422788876114665743501018240393694945569315648604481963147615871209062916732 : Int) * 1 * 42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH1)) = N3.frac (43386557843551075066166310039330523826384822707422788876114665743501018240393694945569315648604481963147615871209062916732) (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43386557843551075066166310039330523826384822707422788876114665743501018240393694945569315648604481963147615871209062916732 : Int) * 42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 = (43386557843551075066166310039330523826384822707422788876114665743501018240393694945569315648604481963147615871209062916732 : Int) * 42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P08LogY ^ 2) * q11EdgeS005G013082P08LogH1)) = q11EdgeS005G013082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 0 5 q11EdgeS005G013082P08LogH1 q11EdgeS005G013082P08LogH0 q11EdgeS005G013082P08LogH1_exact hBridge32
theorem q11EdgeS005G013082P08LogP0_exact : (q11EdgeS005G013082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P08LogP0 := by
  have hBridge1 : q11EdgeS005G013082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P08LogP1_exact : (q11EdgeS005G013082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P08LogP1 := by
  have hBridge1 : q11EdgeS005G013082P08LogP1 = N3.frac (24378137341588178003241) (889959467171642622666025) := by simp only [q11EdgeS005G013082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge10 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (24378137341588178003241 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 1 * 889959467171642622666025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P08LogP0 * (q11EdgeS005G013082P08LogY ^ 2)) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24378137341588178003241 : Int) * 889959467171642622666025 = (24378137341588178003241 : Int) * 889959467171642622666025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P08LogP0 * (q11EdgeS005G013082P08LogY ^ 2)) = q11EdgeS005G013082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 0 q11EdgeS005G013082P08LogP0 q11EdgeS005G013082P08LogP1 q11EdgeS005G013082P08LogP0_exact hBridge19
theorem q11EdgeS005G013082P08LogP2_exact : (q11EdgeS005G013082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P08LogP2 := by
  have hBridge1 : q11EdgeS005G013082P08LogP2 = N3.frac (594293580245335918569274435607858569806504081) (792027853208434042994136645933021439078689300625) := by simp only [q11EdgeS005G013082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P08LogP1 = N3.frac (24378137341588178003241) (889959467171642622666025) := by simp only [q11EdgeS005G013082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge10 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge9.trans hBridge8
  have hInt11 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (792027853208434042994136645933021439078689300625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24378137341588178003241 : Int) * (24378137341588178003241 : Int) * (792027853208434042994136645933021439078689300625 : Int) = (594293580245335918569274435607858569806504081 : Int) * 889959467171642622666025 * 889959467171642622666025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P08LogP1 * (q11EdgeS005G013082P08LogY ^ 2)) = N3.frac (594293580245335918569274435607858569806504081) (792027853208434042994136645933021439078689300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (792027853208434042994136645933021439078689300625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (792027853208434042994136645933021439078689300625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (594293580245335918569274435607858569806504081 : Int) * 792027853208434042994136645933021439078689300625 = (594293580245335918569274435607858569806504081 : Int) * 792027853208434042994136645933021439078689300625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P08LogP1 * (q11EdgeS005G013082P08LogY ^ 2)) = q11EdgeS005G013082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 1 q11EdgeS005G013082P08LogP1 q11EdgeS005G013082P08LogP2 q11EdgeS005G013082P08LogP1_exact hBridge19
theorem q11EdgeS005G013082P08LogP3_exact : (q11EdgeS005G013082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P08LogP3 := by
  have hBridge1 : q11EdgeS005G013082P08LogP3 = N3.frac (14487770520444953908929811097456009444716769765371708203097297726521) (704872686226477938756954016126441105641442596836047866720005280198765625) := by simp only [q11EdgeS005G013082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P08LogP2 = N3.frac (594293580245335918569274435607858569806504081) (792027853208434042994136645933021439078689300625) := by simp only [q11EdgeS005G013082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge10 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge9.trans hBridge8
  have hInt11 : (792027853208434042994136645933021439078689300625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (704872686226477938756954016126441105641442596836047866720005280198765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (594293580245335918569274435607858569806504081 : Int) * (24378137341588178003241 : Int) * (704872686226477938756954016126441105641442596836047866720005280198765625 : Int) = (14487770520444953908929811097456009444716769765371708203097297726521 : Int) * 792027853208434042994136645933021439078689300625 * 889959467171642622666025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P08LogP2 * (q11EdgeS005G013082P08LogY ^ 2)) = N3.frac (14487770520444953908929811097456009444716769765371708203097297726521) (704872686226477938756954016126441105641442596836047866720005280198765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704872686226477938756954016126441105641442596836047866720005280198765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (704872686226477938756954016126441105641442596836047866720005280198765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14487770520444953908929811097456009444716769765371708203097297726521 : Int) * 704872686226477938756954016126441105641442596836047866720005280198765625 = (14487770520444953908929811097456009444716769765371708203097297726521 : Int) * 704872686226477938756954016126441105641442596836047866720005280198765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P08LogP2 * (q11EdgeS005G013082P08LogY ^ 2)) = q11EdgeS005G013082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 2 q11EdgeS005G013082P08LogP2 q11EdgeS005G013082P08LogP3 q11EdgeS005G013082P08LogP2_exact hBridge19
theorem q11EdgeS005G013082P08LogP4_exact : (q11EdgeS005G013082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P08LogP4 := by
  have hBridge1 : q11EdgeS005G013082P08LogP4 = N3.frac (353184859520819522758434877619977147999619558676137395308266096960147064789089010669654561) (627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625) := by simp only [q11EdgeS005G013082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P08LogP3 = N3.frac (14487770520444953908929811097456009444716769765371708203097297726521) (704872686226477938756954016126441105641442596836047866720005280198765625) := by simp only [q11EdgeS005G013082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge10 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge9.trans hBridge8
  have hInt11 : (704872686226477938756954016126441105641442596836047866720005280198765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14487770520444953908929811097456009444716769765371708203097297726521 : Int) * (24378137341588178003241 : Int) * (627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625 : Int) = (353184859520819522758434877619977147999619558676137395308266096960147064789089010669654561 : Int) * 704872686226477938756954016126441105641442596836047866720005280198765625 * 889959467171642622666025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P08LogP3 * (q11EdgeS005G013082P08LogY ^ 2)) = N3.frac (353184859520819522758434877619977147999619558676137395308266096960147064789089010669654561) (627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (353184859520819522758434877619977147999619558676137395308266096960147064789089010669654561 : Int) * 627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625 = (353184859520819522758434877619977147999619558676137395308266096960147064789089010669654561 : Int) * 627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P08LogP3 * (q11EdgeS005G013082P08LogY ^ 2)) = q11EdgeS005G013082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 3 q11EdgeS005G013082P08LogP3 q11EdgeS005G013082P08LogP4 q11EdgeS005G013082P08LogP3_exact hBridge19
theorem q11EdgeS005G013082P08LogP5_exact : (q11EdgeS005G013082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P08LogP5 := by
  have hBridge1 : q11EdgeS005G013082P08LogP5 = N3.frac (8609989012368065340127109327788316901925059374479151731660700074835474383558352900900006702184155864960208432201) (558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625) := by simp only [q11EdgeS005G013082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P08LogP4 = N3.frac (353184859520819522758434877619977147999619558676137395308266096960147064789089010669654561) (627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625) := by simp only [q11EdgeS005G013082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge10 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge9.trans hBridge8
  have hInt11 : (627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (353184859520819522758434877619977147999619558676137395308266096960147064789089010669654561 : Int) * (24378137341588178003241 : Int) * (558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625 : Int) = (8609989012368065340127109327788316901925059374479151731660700074835474383558352900900006702184155864960208432201 : Int) * 627308120257960744172956228812785908205521880082794182420892902921936136262274204782851625390625 * 889959467171642622666025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P08LogP4 * (q11EdgeS005G013082P08LogY ^ 2)) = N3.frac (8609989012368065340127109327788316901925059374479151731660700074835474383558352900900006702184155864960208432201) (558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8609989012368065340127109327788316901925059374479151731660700074835474383558352900900006702184155864960208432201 : Int) * 558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625 = (8609989012368065340127109327788316901925059374479151731660700074835474383558352900900006702184155864960208432201 : Int) * 558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P08LogP4 * (q11EdgeS005G013082P08LogY ^ 2)) = q11EdgeS005G013082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 4 q11EdgeS005G013082P08LogP4 q11EdgeS005G013082P08LogP5 q11EdgeS005G013082P08LogP4_exact hBridge19
theorem q11EdgeS005G013082P08LogP6_exact : (q11EdgeS005G013082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P08LogP6 := by
  have hBridge1 : q11EdgeS005G013082P08LogP6 = N3.frac (209895494653073850649302147914855959887912562710734723907504040376459830512201747900400483263324022244044804810301679551112155306763441) (496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625) := by simp only [q11EdgeS005G013082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P08LogP5 = N3.frac (8609989012368065340127109327788316901925059374479151731660700074835474383558352900900006702184155864960208432201) (558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625) := by simp only [q11EdgeS005G013082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge10 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge9.trans hBridge8
  have hInt11 : (558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8609989012368065340127109327788316901925059374479151731660700074835474383558352900900006702184155864960208432201 : Int) * (24378137341588178003241 : Int) * (496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625 : Int) = (209895494653073850649302147914855959887912562710734723907504040376459830512201747900400483263324022244044804810301679551112155306763441 : Int) * 558278800457219457371858070506282722894148871559404251346361698287700387221600698909584022618699062656382403019541015625 * 889959467171642622666025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P08LogP5 * (q11EdgeS005G013082P08LogY ^ 2)) = N3.frac (209895494653073850649302147914855959887912562710734723907504040376459830512201747900400483263324022244044804810301679551112155306763441) (496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (209895494653073850649302147914855959887912562710734723907504040376459830512201747900400483263324022244044804810301679551112155306763441 : Int) * 496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625 = (209895494653073850649302147914855959887912562710734723907504040376459830512201747900400483263324022244044804810301679551112155306763441 : Int) * 496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P08LogP5 * (q11EdgeS005G013082P08LogY ^ 2)) = q11EdgeS005G013082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08LogY ^ 2) 5 q11EdgeS005G013082P08LogP5 q11EdgeS005G013082P08LogP6 q11EdgeS005G013082P08LogP5_exact hBridge19
def q11EdgeS005G013082P08LogPositive : QI := ⟨((197395887307 : Rat) / 549755813888), ((394791774933 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P08LogPositive_exact : logPos q11EdgeS005G013082P08LogArgument q11EdgeS005G013082P08LogK = q11EdgeS005G013082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P08LogArgument q11EdgeS005G013082P08LogK q11EdgeS005G013082P08LogDown q11EdgeS005G013082P08LogUp q11EdgeS005G013082P08LogY q11EdgeS005G013082P08LogH0 q11EdgeS005G013082P08LogP6 q11EdgeS005G013082P08LogPositive
    q11EdgeS005G013082P08LogDown_exact q11EdgeS005G013082P08LogUp_exact q11EdgeS005G013082P08LogY_exact q11EdgeS005G013082P08LogH0_exact q11EdgeS005G013082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P08LogDown = N3.frac (393620816717) (549755813888) := by simp only [q11EdgeS005G013082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P08LogUp = N3.frac (787241633435) (1099511627776) := by simp only [q11EdgeS005G013082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P08LogY = N3.frac (-156134997171) (943376630605) := by simp only [q11EdgeS005G013082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P08LogH0 = N3.frac (43386557843551075066166310039330523826384822707422788876114665743501018240393694945569315648604481963147615871209062916732) (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125) := by simp only [q11EdgeS005G013082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P08LogP6 = N3.frac (209895494653073850649302147914855959887912562710734723907504040376459830512201747900400483263324022244044804810301679551112155306763441) (496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625) := by simp only [q11EdgeS005G013082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (393620816717 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (943376630605 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-156134997171 : Int) * 1 < (0 : Int) * 943376630605 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082P08LogY) = N3.frac (156134997171) (943376630605) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-156134997171) (943376630605))
  have hInt18 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-156134997171 : Int) * (43386557843551075066166310039330523826384822707422788876114665743501018240393694945569315648604481963147615871209062916732 : Int) * (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 : Int) = (-6774160086162274966049885455806380236366542388580793701873093605333142094599488958252702097779266821413973530306621738853511828565172 : Int) * 943376630605 * 42987467635205898217633071428983769662849463110074127353669850768152929816063253816037969741639827824541445032504658203125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0) = N3.frac (-6774160086162274966049885455806380236366542388580793701873093605333142094599488958252702097779266821413973530306621738853511828565172) (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6774160086162274966049885455806380236366542388580793701873093605333142094599488958252702097779266821413973530306621738853511828565172 : Int) * (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 : Int) = (-13548320172324549932099770911612760472733084777161587403746187210666284189198977916505404195558533642827947060613243477707023657130344 : Int) * 1 * 40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) = N3.frac (-13548320172324549932099770911612760472733084777161587403746187210666284189198977916505404195558533642827947060613243477707023657130344) (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (468712437294890618719126060650724666782558066945791873219623141673030035355180747755131019196798354347986567700844802070311346716314775242316028760986328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (156134997171 : Int) * (209895494653073850649302147914855959887912562710734723907504040376459830512201747900400483263324022244044804810301679551112155306763441 : Int) * (468712437294890618719126060650724666782558066945791873219623141673030035355180747755131019196798354347986567700844802070311346716314775242316028760986328125 : Int) = (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411 : Int) * 943376630605 * 496845503788130822074007613794662329547836432591456957654114966036725417824863723803597367358593510097910199547352716744915499004507773681640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) = N3.frac (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411) (468712437294890618719126060650724666782558066945791873219623141673030035355180747755131019196798354347986567700844802070311346716314775242316028760986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (943376630605 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-156134997171 : Int) * (-156134997171 : Int) * (889959467171642622666025 : Int) = (24378137341588178003241 : Int) * 943376630605 * 943376630605 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) = N3.frac (24378137341588178003241) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082P08LogY ^ 2) = (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogY) := pow_two q11EdgeS005G013082P08LogY
  have hBridge39 : (q11EdgeS005G013082P08LogY ^ 2) = N3.frac (24378137341588178003241) (889959467171642622666025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 889959467171642622666025 - (24378137341588178003241 : Int) * 1) * (889959467171642622666025 : Int) = (865581329830054444662784 : Int) * 1 * 889959467171642622666025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2)) = N3.frac (865581329830054444662784) (889959467171642622666025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (468712437294890618719126060650724666782558066945791873219623141673030035355180747755131019196798354347986567700844802070311346716314775242316028760986328125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (889959467171642622666025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (455873272600796036470882809910432345369881477634451843871074795814130512400858186633537347931823953305600861737153186511295131879692004152364236800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (865581329830054444662784 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411 : Int) * 889959467171642622666025 * (455873272600796036470882809910432345369881477634451843871074795814130512400858186633537347931823953305600861737153186511295131879692004152364236800000000000 : Int) = (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411 : Int) * 468712437294890618719126060650724666782558066945791873219623141673030035355180747755131019196798354347986567700844802070311346716314775242316028760986328125 * (865581329830054444662784 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))) = N3.frac (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411) (455873272600796036470882809910432345369881477634451843871074795814130512400858186633537347931823953305600861737153186511295131879692004152364236800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (455873272600796036470882809910432345369881477634451843871074795814130512400858186633537347931823953305600861737153186511295131879692004152364236800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411 : Int) * (227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000 : Int) = (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411 : Int) * 1 * 455873272600796036470882809910432345369881477634451843871074795814130512400858186633537347931823953305600861737153186511295131879692004152364236800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2)))) = N3.frac (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411) (227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G013082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G013082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((787241633435 : Int) * 549755813888 - (393620816717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082P08LogUp - q11EdgeS005G013082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (787241633434 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (393620816717 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (787241633434 : Int) = (1 : Int) * 1099511627776 * (393620816717 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P08LogUp - q11EdgeS005G013082P08LogDown) / q11EdgeS005G013082P08LogDown) = N3.frac (1) (787241633434) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3510224199026129480825797636310329059348087377785279197807275927768804945486608037078237579075044440453126635376079536136972515473628431973204623360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-13548320172324549932099770911612760472733084777161587403746187210666284189198977916505404195558533642827947060613243477707023657130344 : Int) * 227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000 - (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411 : Int) * 40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625) * (3510224199026129480825797636310329059348087377785279197807275927768804945486608037078237579075044440453126635376079536136972515473628431973204623360000000000 : Int) = (-1172717299677092932574118080463034391829266924734682984317006713214049558116940740030692466515014236499221333718323079870173537728843588497360655666220263099 : Int) * 40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 * 227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) = N3.frac (-1172717299677092932574118080463034391829266924734682984317006713214049558116940740030692466515014236499221333718323079870173537728843588497360655666220263099) (3510224199026129480825797636310329059348087377785279197807275927768804945486608037078237579075044440453126635376079536136972515473628431973204623360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3510224199026129480825797636310329059348087377785279197807275927768804945486608037078237579075044440453126635376079536136972515473628431973204623360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1172717299677092932574118080463034391829266924734682984317006713214049558116940740030692466515014236499221333718323079870173537728843588497360655666220263099 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3510224199026129480825797636310329059348087377785279197807275927768804945486608037078237579075044440453126635376079536136972515473628431973204623360000000000) * (171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 : Int) = (61542222022029347588958724834230597005347994088893031260590776963120602984646219544738374303830692169323929670314761503399416461515001541171565294123557635809089169 : Int) * 3510224199026129480825797636310329059348087377785279197807275927768804945486608037078237579075044440453126635376079536136972515473628431973204623360000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) + ((q11EdgeS005G013082P08LogK : Rat) * L2.lo)) = N3.frac (61542222022029347588958724834230597005347994088893031260590776963120602984646219544738374303830692169323929670314761503399416461515001541171565294123557635809089169) (171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-13548320172324549932099770911612760472733084777161587403746187210666284189198977916505404195558533642827947060613243477707023657130344 : Int) * 227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000 + (32772032463863331297582867377810258845971717455935926208629609409849625412017759389410284644086129061130276670653699928369444918725222497701225411 : Int) * 40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625) * (17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000 : Int) = (-5863586493338571663435637382487410382963554761393770433370900929941287941467861386702727386605887347306842793177552792070197899675323425003119013685112602201 : Int) * 40553372375942027535973261922892001163770343352114974494690728999233281969236794790526808405613123140588235543942059159631236181640625 * 227936636300398018235441404955216172684940738817225921935537397907065256200429093316768673965911976652800430868576593255647565939846002076182118400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) = N3.frac (-5863586493338571663435637382487410382963554761393770433370900929941287941467861386702727386605887347306842793177552792070197899675323425003119013685112602201) (17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (787241633434 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5863586493338571663435637382487410382963554761393770433370900929941287941467861386702727386605887347306842793177552792070197899675323425003119013685112602201 : Int) * 787241633434 + (1 : Int) * 17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000) * (17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000 : Int) = (-5863586493316277211199198236828666495156929069395256825082641751971806878212039850045752217107624843279531911037745139991660182554105709442133618485112602201 : Int) * 17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000 * 787241633434 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) + ((q11EdgeS005G013082P08LogUp - q11EdgeS005G013082P08LogDown) / q11EdgeS005G013082P08LogDown)) = N3.frac (-5863586493316277211199198236828666495156929069395256825082641751971806878212039850045752217107624843279531911037745139991660182554105709442133618485112602201) (17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5863586493316277211199198236828666495156929069395256825082641751971806878212039850045752217107624843279531911037745139991660182554105709442133618485112602201 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000) * (171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 : Int) = (61542222071533131296858561616277824655675479855101134207847927851669111855365948350857067079171311108796253356342549409273177587169226450598855552164151927350749551 : Int) * 17551120995130647404128988181551645296740436888926395989036379638844024727433040185391187895375222202265633176880397680684862577368142159866023116800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) + ((q11EdgeS005G013082P08LogUp - q11EdgeS005G013082P08LogDown) / q11EdgeS005G013082P08LogDown)) + ((q11EdgeS005G013082P08LogK : Rat) * L2.hi)) = N3.frac (61542222071533131296858561616277824655675479855101134207847927851669111855365948350857067079171311108796253356342549409273177587169226450598855552164151927350749551) (171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (394791774614 : Int) * 171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 ≤ (61542222022029347588958724834230597005347994088893031260590776963120602984646219544738374303830692169323929670314761503399416461515001541171565294123557635809089169 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (61542222022029347588958724834230597005347994088893031260590776963120602984646219544738374303830692169323929670314761503399416461515001541171565294123557635809089169 : Int) * 1099511627776 < ((394791774614 : Int)+1) * 171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) + ((q11EdgeS005G013082P08LogK : Rat) * L2.lo))) = N3.frac (394791774614) 1099511627776 := root129_rdn_cert (394791774614 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((394791774933 : Int)-1) * 171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 < (61542222071533131296858561616277824655675479855101134207847927851669111855365948350857067079171311108796253356342549409273177587169226450598855552164151927350749551 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (61542222071533131296858561616277824655675479855101134207847927851669111855365948350857067079171311108796253356342549409273177587169226450598855552164151927350749551 : Int) * 1099511627776 ≤ (394791774933 : Int) * 171397665968072728555947150210465286100980828993421835830433394910586178978838283060460819290773654319000323992972633600438111107110763279941632000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) + ((q11EdgeS005G013082P08LogUp - q11EdgeS005G013082P08LogDown) / q11EdgeS005G013082P08LogDown)) + ((q11EdgeS005G013082P08LogK : Rat) * L2.hi))) = N3.frac (394791774933) 1099511627776 := root129_rup_cert (394791774933 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082P08LogPositive.lo = N3.frac (197395887307) (549755813888) := by simp only [q11EdgeS005G013082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082P08LogPositive.hi = N3.frac (394791774933) (1099511627776) := by simp only [q11EdgeS005G013082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (394791774614 : Int) * 549755813888 = (197395887307 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) + ((q11EdgeS005G013082P08LogK : Rat) * L2.lo))) = q11EdgeS005G013082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (394791774933 : Int) * 1099511627776 = (394791774933 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082P08LogY * q11EdgeS005G013082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P08LogY) * q11EdgeS005G013082P08LogP6) / ((1 : Rat) - (q11EdgeS005G013082P08LogY ^ 2))))) + ((q11EdgeS005G013082P08LogUp - q11EdgeS005G013082P08LogDown) / q11EdgeS005G013082P08LogDown)) + ((q11EdgeS005G013082P08LogK : Rat) * L2.hi))) = q11EdgeS005G013082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082P08LogValue : QI := ⟨((197395887307 : Rat) / 549755813888), ((394791774933 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P08LogValue_exact : logI q11EdgeS005G013082P08LogArgument = q11EdgeS005G013082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P08LogArgument q11EdgeS005G013082P08LogK q11EdgeS005G013082P08LogPositive q11EdgeS005G013082P08LogValue q11EdgeS005G013082P08LogK_exact q11EdgeS005G013082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P08LogArgument = N3.frac (65017462508110155216762031841654517051761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (65017462508110155216762031841654517051761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P08LogPositive.lo = N3.frac (197395887307) (549755813888) := by simp only [q11EdgeS005G013082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P08LogPositive.hi = N3.frac (394791774933) (1099511627776) := by simp only [q11EdgeS005G013082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P08LogValue.lo = N3.frac (197395887307) (549755813888) := by simp only [q11EdgeS005G013082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P08LogValue.hi = N3.frac (394791774933) (1099511627776) := by simp only [q11EdgeS005G013082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (197395887307 : Int) * 549755813888 = (197395887307 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P08LogPositive.lo = q11EdgeS005G013082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (394791774933 : Int) * 1099511627776 = (394791774933 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P08LogPositive.hi = q11EdgeS005G013082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P08AtanMagnitude : Rat := ((98622445135846556569 : Rat) / 235140544831250000000)
def q11EdgeS005G013082P08AtanReduced : Rat := ((98622445135846556569 : Rat) / 235140544831250000000)
def q11EdgeS005G013082P08AtanRatio : Rat := ((-37895654559556886862 : Rat) / 568903534798346556569)
def q11EdgeS005G013082P08AtanDown : Rat := ((-73240383091 : Rat) / 1099511627776)
def q11EdgeS005G013082P08AtanUp : Rat := ((-36620191545 : Rat) / 549755813888)
def q11EdgeS005G013082P08AtanIndex : Nat := 2
theorem q11EdgeS005G013082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P08AtanArgument = q11EdgeS005G013082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P08AtanArgument = N3.frac (-98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-98622445135846556569 : Int) * 1 < (0 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G013082P08AtanArgument) = N3.frac (98622445135846556569) (235140544831250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-98622445135846556569) (235140544831250000000))
  have hBridge8 : q11EdgeS005G013082P08AtanMagnitude = N3.frac (98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (98622445135846556569 : Int) * 235140544831250000000 = (98622445135846556569 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G013082P08AtanArgument) = q11EdgeS005G013082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G013082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P08AtanMagnitude = q11EdgeS005G013082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P08AtanMagnitude = N3.frac (98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (98622445135846556569 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P08AtanReduced = N3.frac (98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (98622445135846556569 : Int) * 235140544831250000000 = (98622445135846556569 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P08AtanMagnitude = q11EdgeS005G013082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P08AtanIndex_exact : atIdx q11EdgeS005G013082P08AtanReduced = q11EdgeS005G013082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P08AtanReduced = N3.frac (98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 235140544831250000000 ≤ (98622445135846556569 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 235140544831250000000 ≤ (98622445135846556569 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (98622445135846556569 : Int) * 8 < (5 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G013082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G013082P08AtanIndex]
theorem q11EdgeS005G013082P08AtanRatio_exact : (q11EdgeS005G013082P08AtanReduced - (q11EdgeS005G013082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P08AtanReduced * ((q11EdgeS005G013082P08AtanIndex : Rat) / 4)) = q11EdgeS005G013082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P08AtanReduced = N3.frac (98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G013082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G013082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G013082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((98622445135846556569 : Int) * 2 - (1 : Int) * 235140544831250000000) * (235140544831250000000 : Int) = (-18947827279778443431 : Int) * 235140544831250000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P08AtanReduced - ((q11EdgeS005G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-18947827279778443431) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (98622445135846556569 : Int) * (1 : Int) * (470281089662500000000 : Int) = (98622445135846556569 : Int) * 235140544831250000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P08AtanReduced * ((q11EdgeS005G013082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (98622445135846556569) (470281089662500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 470281089662500000000 + (98622445135846556569 : Int) * 1) * (470281089662500000000 : Int) = (568903534798346556569 : Int) * 1 * 470281089662500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P08AtanReduced * ((q11EdgeS005G013082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (568903534798346556569) (470281089662500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (568903534798346556569 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (568903534798346556569 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-18947827279778443431 : Int) * 470281089662500000000 * (568903534798346556569 : Int) = (-37895654559556886862 : Int) * 235140544831250000000 * (568903534798346556569 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P08AtanReduced - ((q11EdgeS005G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P08AtanReduced * ((q11EdgeS005G013082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-37895654559556886862) (568903534798346556569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P08AtanRatio = N3.frac (-37895654559556886862) (568903534798346556569) := by simp only [q11EdgeS005G013082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (568903534798346556569 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (568903534798346556569 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-37895654559556886862 : Int) * 568903534798346556569 = (-37895654559556886862 : Int) * 568903534798346556569 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P08AtanReduced - ((q11EdgeS005G013082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P08AtanReduced * ((q11EdgeS005G013082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P08AtanDown_exact : rdn q11EdgeS005G013082P08AtanRatio = q11EdgeS005G013082P08AtanDown := by
  have hBridge1 : q11EdgeS005G013082P08AtanRatio = N3.frac (-37895654559556886862) (568903534798346556569) := by simp only [q11EdgeS005G013082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (568903534798346556569 : Nat) := by decide +kernel
  have hInt3 : (-73240383091 : Int) * 568903534798346556569 ≤ (-37895654559556886862 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-37895654559556886862 : Int) * 1099511627776 < ((-73240383091 : Int)+1) * 568903534798346556569 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P08AtanRatio) = N3.frac (-73240383091) 1099511627776 := root129_rdn_cert (-73240383091 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73240383091 : Int) * 1099511627776 = (-73240383091 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P08AtanRatio) = q11EdgeS005G013082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P08AtanUp_exact : rup q11EdgeS005G013082P08AtanRatio = q11EdgeS005G013082P08AtanUp := by
  have hBridge1 : q11EdgeS005G013082P08AtanRatio = N3.frac (-37895654559556886862) (568903534798346556569) := by simp only [q11EdgeS005G013082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (568903534798346556569 : Nat) := by decide +kernel
  have hInt3 : ((-73240383090 : Int)-1) * 568903534798346556569 < (-37895654559556886862 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-37895654559556886862 : Int) * 1099511627776 ≤ (-73240383090 : Int) * 568903534798346556569 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P08AtanRatio) = N3.frac (-73240383090) 1099511627776 := root129_rup_cert (-73240383090 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P08AtanUp = N3.frac (-36620191545) (549755813888) := by simp only [q11EdgeS005G013082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-73240383090 : Int) * 549755813888 = (-36620191545 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P08AtanRatio) = q11EdgeS005G013082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P08AtanH0 : Rat := ((8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G013082P08AtanH1 : Rat := ((2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G013082P08AtanH2 : Rat := ((1220557698685446115644921504546058737157116146541935281255769515260127302493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G013082P08AtanH3 : Rat := ((144191140344533786761440186452152128678742544955055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G013082P08AtanH4 : Rat := ((13249906632323072973339407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G013082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P08AtanP1 : Rat := ((5364153715316438714281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G013082P08AtanP2 : Rat := ((28774145081543153034660632867725812353346961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G013082P08AtanP3 : Rat := ((154348937244213935757826832811369354030427919533639494205938650041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G013082P08AtanP4 : Rat := ((827951425173694025002315958689500269016942210594487476524977391354605427768738847935521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G013082P08AtanP5 : Rat := ((4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G013082P08AtanP6 : Rat := ((23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G013082P08AtanH6_exact : hsum (-q11EdgeS005G013082P08AtanDown ^ 2) 6 0 = q11EdgeS005G013082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge8 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (-5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P08AtanH5_exact : hsum (-q11EdgeS005G013082P08AtanDown ^ 2) 5 1 = q11EdgeS005G013082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge8 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (-5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5364153715316438714281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH6)) = q11EdgeS005G013082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P08AtanDown ^ 2) 5 0 q11EdgeS005G013082P08AtanH6 q11EdgeS005G013082P08AtanH5 q11EdgeS005G013082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_294dc7491dc6f9e0 : q11EdgeS005G013082P08AtanH4 = N3.frac (13249906632323072973339407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanH4_exact : hsum (-q11EdgeS005G013082P08AtanDown ^ 2) 4 2 = q11EdgeS005G013082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge8 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (-5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P08AtanH4 = N3.frac (13249906632323072973339407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_294dc7491dc6f9e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5364153715316438714281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5364153715316438714281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH5) = N3.frac (-5364153715316438714281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5364153715316438714281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13249906632323072973339407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH5)) = N3.frac (13249906632323072973339407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13249906632323072973339407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13249906632323072973339407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH5)) = q11EdgeS005G013082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P08AtanDown ^ 2) 4 1 q11EdgeS005G013082P08AtanH5 q11EdgeS005G013082P08AtanH4 q11EdgeS005G013082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a06662d69bebe3a7 : q11EdgeS005G013082P08AtanH3 = N3.frac (144191140344533786761440186452152128678742544955055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanH3_exact : hsum (-q11EdgeS005G013082P08AtanDown ^ 2) 3 3 = q11EdgeS005G013082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge8 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (-5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P08AtanH3 = N3.frac (144191140344533786761440186452152128678742544955055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a06662d69bebe3a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P08AtanH4 = N3.frac (13249906632323072973339407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_294dc7491dc6f9e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5364153715316438714281 : Int) * (13249906632323072973339407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-71074535889371734389230283822841466742110971367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH4) = N3.frac (-71074535889371734389230283822841466742110971367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-71074535889371734389230283822841466742110971367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144191140344533786761440186452152128678742544955055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH4)) = N3.frac (144191140344533786761440186452152128678742544955055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144191140344533786761440186452152128678742544955055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144191140344533786761440186452152128678742544955055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH4)) = q11EdgeS005G013082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P08AtanDown ^ 2) 3 2 q11EdgeS005G013082P08AtanH4 q11EdgeS005G013082P08AtanH3 q11EdgeS005G013082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7383ac529cc34f40 : q11EdgeS005G013082P08AtanH2 = N3.frac (1220557698685446115644921504546058737157116146541935281255769515260127302493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanH2_exact : hsum (-q11EdgeS005G013082P08AtanDown ^ 2) 2 4 = q11EdgeS005G013082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge8 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (-5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P08AtanH2 = N3.frac (1220557698685446115644921504546058737157116146541935281255769515260127302493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7383ac529cc34f40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P08AtanH3 = N3.frac (144191140344533786761440186452152128678742544955055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a06662d69bebe3a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5364153715316438714281 : Int) * (144191140344533786761440186452152128678742544955055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-773463441194844951260732693756758862266038798573731344500716447131640455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH3) = N3.frac (-773463441194844951260732693756758862266038798573731344500716447131640455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-773463441194844951260732693756758862266038798573731344500716447131640455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220557698685446115644921504546058737157116146541935281255769515260127302493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH3)) = N3.frac (1220557698685446115644921504546058737157116146541935281255769515260127302493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220557698685446115644921504546058737157116146541935281255769515260127302493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220557698685446115644921504546058737157116146541935281255769515260127302493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH3)) = q11EdgeS005G013082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P08AtanDown ^ 2) 2 3 q11EdgeS005G013082P08AtanH3 q11EdgeS005G013082P08AtanH2 q11EdgeS005G013082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_61fce90b40000375 : q11EdgeS005G013082P08AtanH1 = N3.frac (2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanH1_exact : hsum (-q11EdgeS005G013082P08AtanDown ^ 2) 1 5 = q11EdgeS005G013082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge8 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (-5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P08AtanH1 = N3.frac (2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61fce90b40000375
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P08AtanH2 = N3.frac (1220557698685446115644921504546058737157116146541935281255769515260127302493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7383ac529cc34f40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5364153715316438714281 : Int) * (1220557698685446115644921504546058737157116146541935281255769515260127302493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6547259114161618106546824082175714963555276039491310896739221095116448885562944004360269686002533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH2) = N3.frac (-6547259114161618106546824082175714963555276039491310896739221095116448885562944004360269686002533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6547259114161618106546824082175714963555276039491310896739221095116448885562944004360269686002533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH2)) = N3.frac (2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH2)) = q11EdgeS005G013082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P08AtanDown ^ 2) 1 4 q11EdgeS005G013082P08AtanH2 q11EdgeS005G013082P08AtanH1 q11EdgeS005G013082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cf5917c0018bef8d : q11EdgeS005G013082P08AtanH0 = N3.frac (8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanH0_exact : hsum (-q11EdgeS005G013082P08AtanDown ^ 2) 0 6 = q11EdgeS005G013082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge8 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (-5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P08AtanH0 = N3.frac (8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf5917c0018bef8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P08AtanH1 = N3.frac (2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_61fce90b40000375
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5364153715316438714281 : Int) * (2460517767374489527059703246543656977402568447282442638392093835939547334391076891272160940725742747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13198595523463976871579440311726190738681334958097059763410506453641650931792458077304066331785060790986116590899441069907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH1) = N3.frac (-13198595523463976871579440311726190738681334958097059763410506453641650931792458077304066331785060790986116590899441069907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13198595523463976871579440311726190738681334958097059763410506453641650931792458077304066331785060790986116590899441069907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH1)) = N3.frac (8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P08AtanDown ^ 2)) * q11EdgeS005G013082P08AtanH1)) = q11EdgeS005G013082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P08AtanDown ^ 2) 0 5 q11EdgeS005G013082P08AtanH1 q11EdgeS005G013082P08AtanH0 q11EdgeS005G013082P08AtanH1_exact hBridge33
theorem q11EdgeS005G013082P08AtanP0_exact : (q11EdgeS005G013082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8e4c2b0fbce1f93 : q11EdgeS005G013082P08AtanP1 = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanP1_exact : (q11EdgeS005G013082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P08AtanP1 = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8e4c2b0fbce1f93
  have hBridge2 : q11EdgeS005G013082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge10 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5364153715316438714281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P08AtanP0 * (q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5364153715316438714281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5364153715316438714281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P08AtanP0 * (q11EdgeS005G013082P08AtanDown ^ 2)) = q11EdgeS005G013082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08AtanDown ^ 2) 0 q11EdgeS005G013082P08AtanP0 q11EdgeS005G013082P08AtanP1 q11EdgeS005G013082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9773b23d86b7b4bc : q11EdgeS005G013082P08AtanP2 = N3.frac (28774145081543153034660632867725812353346961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanP2_exact : (q11EdgeS005G013082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P08AtanP2 = N3.frac (28774145081543153034660632867725812353346961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9773b23d86b7b4bc
  have hBridge2 : q11EdgeS005G013082P08AtanP1 = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8e4c2b0fbce1f93
  have hBridge3 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge10 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5364153715316438714281 : Int) * (5364153715316438714281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28774145081543153034660632867725812353346961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P08AtanP1 * (q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (28774145081543153034660632867725812353346961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28774145081543153034660632867725812353346961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28774145081543153034660632867725812353346961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P08AtanP1 * (q11EdgeS005G013082P08AtanDown ^ 2)) = q11EdgeS005G013082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08AtanDown ^ 2) 1 q11EdgeS005G013082P08AtanP1 q11EdgeS005G013082P08AtanP2 q11EdgeS005G013082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_453b607b7968dc95 : q11EdgeS005G013082P08AtanP3 = N3.frac (154348937244213935757826832811369354030427919533639494205938650041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanP3_exact : (q11EdgeS005G013082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P08AtanP3 = N3.frac (154348937244213935757826832811369354030427919533639494205938650041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_453b607b7968dc95
  have hBridge2 : q11EdgeS005G013082P08AtanP2 = N3.frac (28774145081543153034660632867725812353346961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9773b23d86b7b4bc
  have hBridge3 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge10 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28774145081543153034660632867725812353346961 : Int) * (5364153715316438714281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (154348937244213935757826832811369354030427919533639494205938650041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P08AtanP2 * (q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (154348937244213935757826832811369354030427919533639494205938650041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154348937244213935757826832811369354030427919533639494205938650041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (154348937244213935757826832811369354030427919533639494205938650041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P08AtanP2 * (q11EdgeS005G013082P08AtanDown ^ 2)) = q11EdgeS005G013082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08AtanDown ^ 2) 2 q11EdgeS005G013082P08AtanP2 q11EdgeS005G013082P08AtanP3 q11EdgeS005G013082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33af4c87dbb5a617 : q11EdgeS005G013082P08AtanP4 = N3.frac (827951425173694025002315958689500269016942210594487476524977391354605427768738847935521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanP4_exact : (q11EdgeS005G013082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P08AtanP4 = N3.frac (827951425173694025002315958689500269016942210594487476524977391354605427768738847935521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33af4c87dbb5a617
  have hBridge2 : q11EdgeS005G013082P08AtanP3 = N3.frac (154348937244213935757826832811369354030427919533639494205938650041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_453b607b7968dc95
  have hBridge3 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge10 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154348937244213935757826832811369354030427919533639494205938650041 : Int) * (5364153715316438714281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (827951425173694025002315958689500269016942210594487476524977391354605427768738847935521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P08AtanP3 * (q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (827951425173694025002315958689500269016942210594487476524977391354605427768738847935521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (827951425173694025002315958689500269016942210594487476524977391354605427768738847935521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (827951425173694025002315958689500269016942210594487476524977391354605427768738847935521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P08AtanP3 * (q11EdgeS005G013082P08AtanDown ^ 2)) = q11EdgeS005G013082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08AtanDown ^ 2) 3 q11EdgeS005G013082P08AtanP3 q11EdgeS005G013082P08AtanP4 q11EdgeS005G013082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4022de2a0a3b1154 : q11EdgeS005G013082P08AtanP5 = N3.frac (4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanP5_exact : (q11EdgeS005G013082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P08AtanP5 = N3.frac (4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4022de2a0a3b1154
  have hBridge2 : q11EdgeS005G013082P08AtanP4 = N3.frac (827951425173694025002315958689500269016942210594487476524977391354605427768738847935521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33af4c87dbb5a617
  have hBridge3 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge10 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (827951425173694025002315958689500269016942210594487476524977391354605427768738847935521 : Int) * (5364153715316438714281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P08AtanP4 * (q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P08AtanP4 * (q11EdgeS005G013082P08AtanDown ^ 2)) = q11EdgeS005G013082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08AtanDown ^ 2) 4 q11EdgeS005G013082P08AtanP4 q11EdgeS005G013082P08AtanP5 q11EdgeS005G013082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4c29df6f3b8d67e2 : q11EdgeS005G013082P08AtanP6 = N3.frac (23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanP6_exact : (q11EdgeS005G013082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P08AtanP6 = N3.frac (23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c29df6f3b8d67e2
  have hBridge2 : q11EdgeS005G013082P08AtanP5 = N3.frac (4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4022de2a0a3b1154
  have hBridge3 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-73240383091 : Int) * (-73240383091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5364153715316438714281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P08AtanDown ^ 2) = (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanDown) := pow_two q11EdgeS005G013082P08AtanDown
  have hBridge10 : (q11EdgeS005G013082P08AtanDown ^ 2) = N3.frac (5364153715316438714281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4441258713447011208958561347783094129555763331722857168649030317863535603227689358529348788256088436429875401 : Int) * (5364153715316438714281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P08AtanP5 * (q11EdgeS005G013082P08AtanDown ^ 2)) = N3.frac (23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P08AtanP5 * (q11EdgeS005G013082P08AtanDown ^ 2)) = q11EdgeS005G013082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P08AtanDown ^ 2) 5 q11EdgeS005G013082P08AtanP5 q11EdgeS005G013082P08AtanP6 q11EdgeS005G013082P08AtanP5_exact hBridge19
def q11EdgeS005G013082P08AtanSeries : QI := ⟨((-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579 : Rat) / (45045 * 2 ^ 520)), ((-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G013082P08AtanShifted : QI := ⟨((5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G013082P08AtanPositive : QI := ⟨((5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G013082P08AtanValue : QI := ⟨((-436653592269 : Rat) / 1099511627776), ((-436653592267 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_83a4d5ff4315e5b5 : q11EdgeS005G013082P08AtanSeries.lo = N3.frac (-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_319f9acde9c416fe : q11EdgeS005G013082P08AtanSeries.hi = N3.frac (-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanSeries_exact : atser q11EdgeS005G013082P08AtanRatio = q11EdgeS005G013082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P08AtanRatio q11EdgeS005G013082P08AtanDown q11EdgeS005G013082P08AtanUp q11EdgeS005G013082P08AtanH0 q11EdgeS005G013082P08AtanP6 q11EdgeS005G013082P08AtanSeries
    q11EdgeS005G013082P08AtanDown_exact q11EdgeS005G013082P08AtanUp_exact q11EdgeS005G013082P08AtanH0_exact q11EdgeS005G013082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P08AtanDown = N3.frac (-73240383091) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P08AtanUp = N3.frac (-36620191545) (549755813888) := by simp only [q11EdgeS005G013082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P08AtanH0 = N3.frac (8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf5917c0018bef8d
  have hBridge7 : q11EdgeS005G013082P08AtanP6 = N3.frac (23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4c29df6f3b8d67e2
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-73240383091 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-73240383091 : Int) * (8934297232047674286286180490678709953813749237195162412194824163959702359356562281314417082783892525134418374294670623477933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-654351351924032587103189866796479071614993910595182721401112571895792396285611169748268818164446949305016148002811103383187631704830903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanH0) = N3.frac (-654351351924032587103189866796479071614993910595182721401112571895792396285611169748268818164446949305016148002811103383187631704830903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G013082P08AtanDown) = N3.frac (73240383091) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-73240383091) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (73240383091 : Int) * (23823594428418291829254168567351133971151183971546566222006983333782418504610701816519411013366137929203819406255366088709469301681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1744849182541968870766410466681487687160376856354289353845392014243476653318175150860251254856620463382033169934523174111531821454420690275971 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G013082P08AtanDown) * q11EdgeS005G013082P08AtanP6) = N3.frac (1744849182541968870766410466681487687160376856354289353845392014243476653318175150860251254856620463382033169934523174111531821454420690275971) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1744849182541968870766410466681487687160376856354289353845392014243476653318175150860251254856620463382033169934523174111531821454420690275971 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1744849182541968870766410466681487687160376856354289353845392014243476653318175150860251254856620463382033169934523174111531821454420690275971 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G013082P08AtanDown) * q11EdgeS005G013082P08AtanP6) / (13 : Rat)) = N3.frac (1744849182541968870766410466681487687160376856354289353845392014243476653318175150860251254856620463382033169934523174111531821454420690275971) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-654351351924032587103189866796479071614993910595182721401112571895792396285611169748268818164446949305016148002811103383187631704830903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1744849182541968870766410466681487687160376856354289353845392014243476653318175150860251254856620463382033169934523174111531821454420690275971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanH0) - (((-q11EdgeS005G013082P08AtanDown) * q11EdgeS005G013082P08AtanP6) / (13 : Rat))) = N3.frac (-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-654351351924032587103189866796479071614993910595182721401112571895792396285611169748268818164446949305016148002811103383187631704830903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1744849182541968870766410466681487687160376856354289353845392014243476653318175150860251254856620463382033169934523174111531821454420690275971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10283809177729116737213149746796599176696581255755439081404727972911434645828107543581213398964331698152245751938261231921277376511946150155708304887920460600549 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanH0) + (((-q11EdgeS005G013082P08AtanDown) * q11EdgeS005G013082P08AtanP6) / (13 : Rat))) = N3.frac (-10283809177729116737213149746796599176696581255755439081404727972911434645828107543581213398964331698152245751938261231921277376511946150155708304887920460600549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-36620191545 : Int) * 1099511627776 - (-73240383091 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G013082P08AtanUp - q11EdgeS005G013082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10283809177729116737213149746796599176696581255755439081404727972911434645828107543581213398964331698152245751938261231921277376511946150155708304887920460600549 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanH0) + (((-q11EdgeS005G013082P08AtanDown) * q11EdgeS005G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P08AtanUp - q11EdgeS005G013082P08AtanDown)) = N3.frac (-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G013082P08AtanSeries.lo = N3.frac (-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83a4d5ff4315e5b5
  have hBridge53 : q11EdgeS005G013082P08AtanSeries.hi = N3.frac (-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_319f9acde9c416fe
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanH0) - (((-q11EdgeS005G013082P08AtanDown) * q11EdgeS005G013082P08AtanP6) / (13 : Rat))) = q11EdgeS005G013082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G013082P08AtanDown * q11EdgeS005G013082P08AtanH0) + (((-q11EdgeS005G013082P08AtanDown) * q11EdgeS005G013082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P08AtanUp - q11EdgeS005G013082P08AtanDown)) = q11EdgeS005G013082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f9caa0668fcfc548 : q11EdgeS005G013082P08AtanShifted.lo = N3.frac (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ac492ef9129e311 : q11EdgeS005G013082P08AtanShifted.hi = N3.frac (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanShifted_exact : atanS q11EdgeS005G013082P08AtanReduced = q11EdgeS005G013082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P08AtanReduced q11EdgeS005G013082P08AtanRatio q11EdgeS005G013082P08AtanIndex q11EdgeS005G013082P08AtanSeries q11EdgeS005G013082P08AtanShifted
    q11EdgeS005G013082P08AtanIndex_exact q11EdgeS005G013082P08AtanRatio_exact q11EdgeS005G013082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P08AtanSeries.lo = N3.frac (-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83a4d5ff4315e5b5
  have hBridge9 : q11EdgeS005G013082P08AtanSeries.hi = N3.frac (-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_319f9acde9c416fe
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10283809177729128829017984762640873587921115358465111102816342508136656794394766250874420893918127159693441908318072469411145022757542743071230984023304073079579 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G013082P08AtanSeries.lo) = N3.frac (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-10283809177588497573764165876734015129480548079512993478068384347420983920581782673606077056606012509739750756097366827808913615183620696091234764076298619622629 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G013082P08AtanSeries.hi) = N3.frac (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082P08AtanShifted.lo = N3.frac (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9caa0668fcfc548
  have hBridge21 : q11EdgeS005G013082P08AtanShifted.hi = N3.frac (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ac492ef9129e311
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G013082P08AtanSeries.lo) = q11EdgeS005G013082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G013082P08AtanSeries.hi) = q11EdgeS005G013082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_acc1a6f21d8e3cfb : q11EdgeS005G013082P08AtanPositive.lo = N3.frac (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc1182fca192fa42 : q11EdgeS005G013082P08AtanPositive.hi = N3.frac (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P08AtanPositive_exact : atanP q11EdgeS005G013082P08AtanMagnitude = q11EdgeS005G013082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P08AtanMagnitude q11EdgeS005G013082P08AtanReduced q11EdgeS005G013082P08AtanShifted q11EdgeS005G013082P08AtanPositive
    q11EdgeS005G013082P08AtanReduced_exact q11EdgeS005G013082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P08AtanMagnitude = N3.frac (98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (98622445135846556569 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P08AtanShifted.lo = N3.frac (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9caa0668fcfc548
  have hBridge10 : q11EdgeS005G013082P08AtanShifted.hi = N3.frac (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ac492ef9129e311
  have hBridge11 : q11EdgeS005G013082P08AtanPositive.lo = N3.frac (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acc1a6f21d8e3cfb
  have hBridge12 : q11EdgeS005G013082P08AtanPositive.hi = N3.frac (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc1182fca192fa42
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P08AtanShifted.lo = q11EdgeS005G013082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P08AtanShifted.hi = q11EdgeS005G013082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P08AtanValue_exact : atanI q11EdgeS005G013082P08AtanArgument = q11EdgeS005G013082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P08AtanArgument q11EdgeS005G013082P08AtanMagnitude q11EdgeS005G013082P08AtanPositive q11EdgeS005G013082P08AtanValue
    q11EdgeS005G013082P08AtanMagnitude_exact q11EdgeS005G013082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P08AtanArgument = N3.frac (-98622445135846556569) (235140544831250000000) := by simp only [q11EdgeS005G013082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-98622445135846556569 : Int) * 1 < (0 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P08AtanPositive.lo = N3.frac (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acc1a6f21d8e3cfb
  have hBridge10 : q11EdgeS005G013082P08AtanPositive.hi = N3.frac (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc1182fca192fa42
  have hBridge11 : (-q11EdgeS005G013082P08AtanPositive.hi) = N3.frac (-1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-436653592269 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2205756687402387913482784831455665368927848855888057155237431771265974083722681140427401721358327628716865609207905993681060703029900525675635055722893212153968423736593874944 rfl
  have hInt14 : (-1171147591815095747101104750202042884711409722442602054897854574791991425052050150996041545202995342713053570699456953669267228591920441490062373464373654790708275975199314031 : Int) * 1099511627776 < ((-436653592269 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 743240911251246297212097766416318707304123963392139913608065422251832853458290166066936304818079426460368204522612874291143123392287624926108614782375626246031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G013082P08AtanPositive.hi)) = N3.frac (-436653592269) 1099511627776 := root129_rdn_cert (-436653592269 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G013082P08AtanPositive.lo) = N3.frac (-5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-436653592267 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11030051370858893474822375144792090539226153458433638600532199600915025265945657830711885284375463247240003955082530664926528714114206815642155220854913274075607823151332851711 rfl
  have hInt19 : (-5855737959062067093868824905031749332257395831708838111147377864226456599795613916016904137752400766911174921585100696632248889031681229418663488957140388557802902307161632213 : Int) * 1099511627776 ≤ (-436653592267 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3714936622409277578652037844567829841933710637967346743695286366674009419959198701759804846506572028646165113570063674934490417996733937366563131671430917924392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G013082P08AtanPositive.lo)) = N3.frac (-436653592267) 1099511627776 := root129_rup_cert (-436653592267 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G013082P08AtanValue.lo = N3.frac (-436653592269) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G013082P08AtanValue.hi = N3.frac (-436653592267) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-436653592269 : Int) * 1099511627776 = (-436653592269 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G013082P08AtanPositive.hi)) = q11EdgeS005G013082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-436653592267 : Int) * 1099511627776 = (-436653592267 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G013082P08AtanPositive.lo)) = q11EdgeS005G013082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G013082P08 : EV := ⟨⟨((-32161634665 : Rat) / 549755813888), ((-64323269253 : Rat) / 1099511627776)⟩, ⟨((197395887307 : Rat) / 1099511627776), ((394791774933 : Rat) / 2199023255552)⟩, ⟨((-436653592269 : Rat) / 1099511627776), ((-436653592267 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082P08AtU_exact : edge q11EdgeS005G013082P08U q11EdgeS005G013082Y = q11EdgeS005G013082P08 := by
  refine q11Edge082_exact q11EdgeS005G013082P08U q11EdgeS005G013082Y q11EdgeS005G013082P08LogArgument q11EdgeS005G013082P08AtanArgument q11EdgeS005G013082P08LogValue q11EdgeS005G013082P08AtanValue q11EdgeS005G013082P08
    q11EdgeS005G013082P08LogArgument_exact q11EdgeS005G013082P08AtanArgument_exact q11EdgeS005G013082P08LogValue_exact q11EdgeS005G013082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P08U = N3.frac (-98622445135846556569) (213081574157867845000) := by simp only [q11EdgeS005G013082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-98622445135846556569 : Int) * 1 < (0 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G013082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P08LogValue.lo = N3.frac (197395887307) (549755813888) := by simp only [q11EdgeS005G013082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P08LogValue.hi = N3.frac (394791774933) (1099511627776) := by simp only [q11EdgeS005G013082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (197395887307 : Int) * (1099511627776 : Int) = (197395887307 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.lo) = N3.frac (197395887307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (394791774933 : Int) * (2199023255552 : Int) = (394791774933 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.hi) = N3.frac (394791774933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P08AtanValue.lo = N3.frac (-436653592269) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P08AtanValue.hi = N3.frac (-436653592267) (1099511627776) := by simp only [q11EdgeS005G013082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((394791774933 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1804231480619 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1804231480619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-98622445135846556569 : Int) * (-1804231480619 : Int) * (468571336902779461306878525440000 : Int) = (177937720209714527350479610636211 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.hi) - (1 : Rat))) = N3.frac (177937720209714527350479610636211) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (-436653592269 : Int) * (2928570855642371633167990784 : Int) = (-1283437044858189411370078125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P08AtanValue.lo) = N3.frac (-1283437044858189411370078125) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((177937720209714527350479610636211 : Int) * 2928570855642371633167990784 + (-1283437044858189411370078125 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (-27412206967595778468732889363789 : Int) * 468571336902779461306878525440000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P08AtanValue.lo)) = N3.frac (-27412206967595778468732889363789) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((197395887307 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-902115740469 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.lo) - (1 : Rat)) = N3.frac (-902115740469) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-98622445135846556569 : Int) * (-902115740469 : Int) * (234285668451389730653439262720000 : Int) = (88968860120587543674407331090861 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.lo) - (1 : Rat))) = N3.frac (88968860120587543674407331090861) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (-436653592267 : Int) * (2928570855642371633167990784 : Int) = (-1283437044852310897749296875 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P08AtanValue.hi) = N3.frac (-1283437044852310897749296875) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((88968860120587543674407331090861 : Int) * 2928570855642371633167990784 + (-1283437044852310897749296875 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (-13706103467597328145536418909139 : Int) * 234285668451389730653439262720000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P08AtanValue.hi)) = N3.frac (-13706103467597328145536418909139) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt79 : (-64323269330 : Int) * 468571336902779461306878525440000 ≤ (-27412206967595778468732889363789 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-27412206967595778468732889363789 : Int) * 1099511627776 < ((-64323269330 : Int)+1) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P08AtanValue.lo))) = N3.frac (-64323269330) 1099511627776 := root129_rdn_cert (-64323269330 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt83 : ((-64323269253 : Int)-1) * 234285668451389730653439262720000 < (-13706103467597328145536418909139 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-13706103467597328145536418909139 : Int) * 1099511627776 ≤ (-64323269253 : Int) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P08AtanValue.hi))) = N3.frac (-64323269253) 1099511627776 := root129_rup_cert (-64323269253 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P08.g.lo = N3.frac (-32161634665) (549755813888) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-64323269330 : Int) * 549755813888 = (-32161634665 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P08AtanValue.lo))) = q11EdgeS005G013082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P08.g.hi = N3.frac (-64323269253) (1099511627776) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-64323269253 : Int) * 1099511627776 = (-64323269253 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P08AtanValue.hi))) = q11EdgeS005G013082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P08.l.lo = N3.frac (197395887307) (1099511627776) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (197395887307 : Int) * 1099511627776 = (197395887307 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.lo) = q11EdgeS005G013082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P08.l.hi = N3.frac (394791774933) (2199023255552) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (394791774933 : Int) * 2199023255552 = (394791774933 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P08LogValue.hi) = q11EdgeS005G013082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P08.a.lo = N3.frac (-436653592269) (1099511627776) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-436653592269 : Int) * 1099511627776 = (-436653592269 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P08AtanValue.lo = q11EdgeS005G013082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P08.a.hi = N3.frac (-436653592267) (1099511627776) := by simp only [q11EdgeS005G013082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-436653592267 : Int) * 1099511627776 = (-436653592267 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P08AtanValue.hi = q11EdgeS005G013082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P08_exact : edge (q11EdgeS005G013082X - pinnedEdge 8) q11EdgeS005G013082Y = q11EdgeS005G013082P08 := by
  rw [q11EdgeS005G013082P08U_exact]
  exact q11EdgeS005G013082P08AtU_exact

end Li2Lean.P0.Q11Data
end
