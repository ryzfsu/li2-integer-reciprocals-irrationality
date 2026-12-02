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

def q11EdgeS005G013082F02U : Rat := ((700433457956157862181 : Rat) / 213081574157867845000)
def q11EdgeS005G013082F02LogArgument : Rat := ((545898104847957854695549199344540190076761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082F02AtanArgument : Rat := ((700433457956157862181 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082F02U_exact : q11EdgeS005G013082X + frequencyEdge 2 = q11EdgeS005G013082F02U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 2 + (5 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (700433457956157862181 : Int) * 213081574157867845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X + frequencyEdge 2) = N3.frac (700433457956157862181) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082F02U = N3.frac (700433457956157862181) (213081574157867845000) := by simp only [q11EdgeS005G013082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (700433457956157862181 : Int) * 213081574157867845000 = (700433457956157862181 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X + frequencyEdge 2) = q11EdgeS005G013082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082F02LogArgument_exact : q11EdgeS005G013082F02U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082F02LogArgument := by
  have hBridge1 : q11EdgeS005G013082F02U = N3.frac (700433457956157862181) (213081574157867845000) := by simp only [q11EdgeS005G013082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (700433457956157862181 : Int) * (700433457956157862181 : Int) * (45403757245594933818098316484944025000000 : Int) = (490607029024420763604572636844540190076761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02U * q11EdgeS005G013082F02U) = N3.frac (490607029024420763604572636844540190076761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02U ^ 2) = (q11EdgeS005G013082F02U * q11EdgeS005G013082F02U) := pow_two q11EdgeS005G013082F02U
  have hBridge8 : (q11EdgeS005G013082F02U ^ 2) = N3.frac (490607029024420763604572636844540190076761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((490607029024420763604572636844540190076761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (545898104847957854695549199344540190076761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082F02U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (545898104847957854695549199344540190076761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082F02LogArgument = N3.frac (545898104847957854695549199344540190076761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (545898104847957854695549199344540190076761 : Int) * 45403757245594933818098316484944025000000 = (545898104847957854695549199344540190076761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082F02U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082F02AtanArgument_exact : q11EdgeS005G013082F02U / q11EdgeS005G013082Y = q11EdgeS005G013082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G013082F02U = N3.frac (700433457956157862181) (213081574157867845000) := by simp only [q11EdgeS005G013082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (700433457956157862181 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (700433457956157862181 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02U / q11EdgeS005G013082Y) = N3.frac (700433457956157862181) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082F02AtanArgument = N3.frac (700433457956157862181) (235140544831250000000) := by simp only [q11EdgeS005G013082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (700433457956157862181 : Int) * 235140544831250000000 = (700433457956157862181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F02U / q11EdgeS005G013082Y) = q11EdgeS005G013082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082F02LogK : Int := 4
def q11EdgeS005G013082F02LogDown : Rat := ((826227484069 : Rat) / 1099511627776)
def q11EdgeS005G013082F02LogUp : Rat := ((413113742035 : Rat) / 549755813888)
def q11EdgeS005G013082F02LogY : Rat := ((-273284143707 : Rat) / 1925739111845)
theorem q11EdgeS005G013082F02LogK_exact : logRed q11EdgeS005G013082F02LogArgument = q11EdgeS005G013082F02LogK := by
  have hBridge1 : q11EdgeS005G013082F02LogArgument = N3.frac (545898104847957854695549199344540190076761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-6462468496460372025031683141898180595159 : Int) * 545898104847957854695549199344540190076761 + (77699501514263341463148292826176933029635 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082F02LogArgument.num = (545898104847957854695549199344540190076761 : Int) ∧ q11EdgeS005G013082F02LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (-6462468496460372025031683141898180595159) (77699501514263341463148292826176933029635) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 545898104847957854695549199344540190076761 := by decide +kernel
  have hInt6 : (545898104847957854695549199344540190076761 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 545898104847957854695549199344540190076761 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45403757245594933818098316484944025000000 := by decide +kernel
  have hInt9 : (45403757245594933818098316484944025000000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 45403757245594933818098316484944025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (363230057964759470544786531879552200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (545898104847957854695549199344540190076761 : Int) * 1 * (363230057964759470544786531879552200000000 : Int) = (545898104847957854695549199344540190076761 : Int) * 45403757245594933818098316484944025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F02LogArgument / pow2z (3 : Int)) = N3.frac (545898104847957854695549199344540190076761) (363230057964759470544786531879552200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (363230057964759470544786531879552200000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 363230057964759470544786531879552200000000 < (545898104847957854695549199344540190076761 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 135 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 545898104847957854695549199344540190076761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082F02LogArgument (3) he hBridge42
theorem q11EdgeS005G013082F02LogDown_exact : rdn (q11EdgeS005G013082F02LogArgument / pow2z q11EdgeS005G013082F02LogK) = q11EdgeS005G013082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogArgument = N3.frac (545898104847957854695549199344540190076761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (726460115929518941089573063759104400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (545898104847957854695549199344540190076761 : Int) * 1 * (726460115929518941089573063759104400000000 : Int) = (545898104847957854695549199344540190076761 : Int) * 45403757245594933818098316484944025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02LogArgument / pow2z q11EdgeS005G013082F02LogK) = N3.frac (545898104847957854695549199344540190076761) (726460115929518941089573063759104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (726460115929518941089573063759104400000000 : Nat) := by decide +kernel
  have hInt17 : (826227484069 : Int) * 726460115929518941089573063759104400000000 ≤ (545898104847957854695549199344540190076761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (545898104847957854695549199344540190076761 : Int) * 1099511627776 < ((826227484069 : Int)+1) * 726460115929518941089573063759104400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082F02LogArgument / pow2z q11EdgeS005G013082F02LogK)) = N3.frac (826227484069) 1099511627776 := root129_rdn_cert (826227484069 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F02LogDown = N3.frac (826227484069) (1099511627776) := by simp only [q11EdgeS005G013082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (826227484069 : Int) * 1099511627776 = (826227484069 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082F02LogArgument / pow2z q11EdgeS005G013082F02LogK)) = q11EdgeS005G013082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F02LogUp_exact : rup (q11EdgeS005G013082F02LogArgument / pow2z q11EdgeS005G013082F02LogK) = q11EdgeS005G013082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G013082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G013082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogArgument = N3.frac (545898104847957854695549199344540190076761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (726460115929518941089573063759104400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (545898104847957854695549199344540190076761 : Int) * 1 * (726460115929518941089573063759104400000000 : Int) = (545898104847957854695549199344540190076761 : Int) * 45403757245594933818098316484944025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02LogArgument / pow2z q11EdgeS005G013082F02LogK) = N3.frac (545898104847957854695549199344540190076761) (726460115929518941089573063759104400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (726460115929518941089573063759104400000000 : Nat) := by decide +kernel
  have hInt17 : ((826227484070 : Int)-1) * 726460115929518941089573063759104400000000 < (545898104847957854695549199344540190076761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (545898104847957854695549199344540190076761 : Int) * 1099511627776 ≤ (826227484070 : Int) * 726460115929518941089573063759104400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082F02LogArgument / pow2z q11EdgeS005G013082F02LogK)) = N3.frac (826227484070) 1099511627776 := root129_rup_cert (826227484070 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082F02LogUp = N3.frac (413113742035) (549755813888) := by simp only [q11EdgeS005G013082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (826227484070 : Int) * 549755813888 = (413113742035 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082F02LogArgument / pow2z q11EdgeS005G013082F02LogK)) = q11EdgeS005G013082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082F02LogY_exact : logCoordinate q11EdgeS005G013082F02LogDown = q11EdgeS005G013082F02LogY := by
  have hBridge1 : q11EdgeS005G013082F02LogDown = N3.frac (826227484069) (1099511627776) := by simp only [q11EdgeS005G013082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((826227484069 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273284143707 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082F02LogDown - (1 : Rat)) = N3.frac (-273284143707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((826227484069 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925739111845 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082F02LogDown + (1 : Rat)) = N3.frac (1925739111845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-273284143707 : Int) * 1099511627776 * (1925739111845 : Int) = (-273284143707 : Int) * 1099511627776 * (1925739111845 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082F02LogDown - (1 : Rat)) / (q11EdgeS005G013082F02LogDown + (1 : Rat))) = N3.frac (-273284143707) (1925739111845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082F02LogDown = ((q11EdgeS005G013082F02LogDown - (1 : Rat)) / (q11EdgeS005G013082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082F02LogDown = N3.frac (-273284143707) (1925739111845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-273284143707 : Int) * 1925739111845 = (-273284143707 : Int) * 1925739111845 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082F02LogDown = q11EdgeS005G013082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082F02LogH0 : Rat := ((54375891288416481083748396352074599250108374065138709239106127485336345594322992829707141918898099242003046997534846982523068 : Rat) / 54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125)
def q11EdgeS005G013082F02LogH1 : Rat := ((14742201922706472303522217995699205274184427511838095152070037302927624415613721138471152562196179021 : Rat) / 43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375)
def q11EdgeS005G013082F02LogH2 : Rat := ((796904418488727977363742147962624171108038620782607975555062934424811827168 : Rat) / 3927131387035799442573217042129947319966897667402571470711044384142416203125)
def q11EdgeS005G013082F02LogH3 : Rat := ((153688966551528658834988526083626093550616403166407 : Rat) / 1058962373620966652446413513010240418966284352448125)
def q11EdgeS005G013082F02LogH4 : Rat := ((41465340404600277661660916 : Rat) / 367138641562067372511098475)
def q11EdgeS005G013082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F02LogP1 : Rat := ((74684223201668227701849 : Rat) / 3708471126889569419304025)
def q11EdgeS005G013082F02LogP2 : Rat := ((5577733195236598820069410521058816396038018801 : Rat) / 13752758098973592888914461207925200246315381200625)
def q11EdgeS005G013082F02LogP3 : Rat := ((416568670912404252116736925730604521821733082714202927933223284463049 : Rat) / 51001706325140252500950870677012302856712956719513915204039537456395015625)
def q11EdgeS005G013082F02LogP4 : Rat := ((31111107597244278210253945536442250813944067936975750631296971450013311715711567821229477601 : Rat) / 189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625)
def q11EdgeS005G013082F02LogP5 : Rat := ((2323508903843707790306429983648453520087924309676111255273451304303712072763667150166599179584638894691971051784249 : Rat) / 701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625)
def q11EdgeS005G013082F02LogP6 : Rat := ((173529457585726952445709091063675446720181709032695785024422253117869625282257551447816539029064055429414872261068136952846873080246376401 : Rat) / 2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625)
theorem q11EdgeS005G013082F02LogH6_exact : hsum (q11EdgeS005G013082F02LogY ^ 2) 6 0 = q11EdgeS005G013082F02LogH6 := by
  have hBridge1 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge8 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082F02LogH5_exact : hsum (q11EdgeS005G013082F02LogY ^ 2) 5 1 = q11EdgeS005G013082F02LogH5 := by
  have hBridge1 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge8 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74684223201668227701849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3708471126889569419304025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH6)) = q11EdgeS005G013082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 5 0 q11EdgeS005G013082F02LogH6 q11EdgeS005G013082F02LogH5 q11EdgeS005G013082F02LogH6_exact hBridge32
theorem q11EdgeS005G013082F02LogH4_exact : hsum (q11EdgeS005G013082F02LogY ^ 2) 4 2 = q11EdgeS005G013082F02LogH4 := by
  have hBridge1 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge8 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogH4 = N3.frac (41465340404600277661660916) (367138641562067372511098475) := by simp only [q11EdgeS005G013082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40793182395785263612344275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74684223201668227701849 : Int) * (1 : Int) * (40793182395785263612344275 : Int) = (74684223201668227701849 : Int) * 3708471126889569419304025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH5) = N3.frac (74684223201668227701849) (40793182395785263612344275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40793182395785263612344275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (367138641562067372511098475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40793182395785263612344275 + (74684223201668227701849 : Int) * 9) * (367138641562067372511098475 : Int) = (41465340404600277661660916 : Int) * 9 * 40793182395785263612344275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH5)) = N3.frac (41465340404600277661660916) (367138641562067372511098475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367138641562067372511098475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (367138641562067372511098475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41465340404600277661660916 : Int) * 367138641562067372511098475 = (41465340404600277661660916 : Int) * 367138641562067372511098475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH5)) = q11EdgeS005G013082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 4 1 q11EdgeS005G013082F02LogH5 q11EdgeS005G013082F02LogH4 q11EdgeS005G013082F02LogH5_exact hBridge32
theorem q11EdgeS005G013082F02LogH3_exact : hsum (q11EdgeS005G013082F02LogY ^ 2) 3 3 = q11EdgeS005G013082F02LogH3 := by
  have hBridge1 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge8 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogH3 = N3.frac (153688966551528658834988526083626093550616403166407) (1058962373620966652446413513010240418966284352448125) := by simp only [q11EdgeS005G013082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F02LogH4 = N3.frac (41465340404600277661660916) (367138641562067372511098475) := by simp only [q11EdgeS005G013082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (367138641562067372511098475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (151280339088709521778059073287177202709469193206875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74684223201668227701849 : Int) * (41465340404600277661660916 : Int) * (151280339088709521778059073287177202709469193206875 : Int) = (344089637545591008132778970921270120163887137076 : Int) * 3708471126889569419304025 * 367138641562067372511098475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH4) = N3.frac (344089637545591008132778970921270120163887137076) (151280339088709521778059073287177202709469193206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (151280339088709521778059073287177202709469193206875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1058962373620966652446413513010240418966284352448125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 151280339088709521778059073287177202709469193206875 + (344089637545591008132778970921270120163887137076 : Int) * 7) * (1058962373620966652446413513010240418966284352448125 : Int) = (153688966551528658834988526083626093550616403166407 : Int) * 7 * 151280339088709521778059073287177202709469193206875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH4)) = N3.frac (153688966551528658834988526083626093550616403166407) (1058962373620966652446413513010240418966284352448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1058962373620966652446413513010240418966284352448125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1058962373620966652446413513010240418966284352448125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (153688966551528658834988526083626093550616403166407 : Int) * 1058962373620966652446413513010240418966284352448125 = (153688966551528658834988526083626093550616403166407 : Int) * 1058962373620966652446413513010240418966284352448125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH4)) = q11EdgeS005G013082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 3 2 q11EdgeS005G013082F02LogH4 q11EdgeS005G013082F02LogH3 q11EdgeS005G013082F02LogH4_exact hBridge32
theorem q11EdgeS005G013082F02LogH2_exact : hsum (q11EdgeS005G013082F02LogY ^ 2) 2 4 = q11EdgeS005G013082F02LogH2 := by
  have hBridge1 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge8 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogH2 = N3.frac (796904418488727977363742147962624171108038620782607975555062934424811827168) (3927131387035799442573217042129947319966897667402571470711044384142416203125) := by simp only [q11EdgeS005G013082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F02LogH3 = N3.frac (153688966551528658834988526083626093550616403166407) (1058962373620966652446413513010240418966284352448125) := by simp only [q11EdgeS005G013082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1058962373620966652446413513010240418966284352448125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3927131387035799442573217042129947319966897667402571470711044384142416203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74684223201668227701849 : Int) * (153688966551528658834988526083626093550616403166407 : Int) * (3927131387035799442573217042129947319966897667402571470711044384142416203125 : Int) = (11478141081568088849098739536634707114659087302093681412854057596328586543 : Int) * 3708471126889569419304025 * 1058962373620966652446413513010240418966284352448125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH3) = N3.frac (11478141081568088849098739536634707114659087302093681412854057596328586543) (3927131387035799442573217042129947319966897667402571470711044384142416203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3927131387035799442573217042129947319966897667402571470711044384142416203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3927131387035799442573217042129947319966897667402571470711044384142416203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3927131387035799442573217042129947319966897667402571470711044384142416203125 + (11478141081568088849098739536634707114659087302093681412854057596328586543 : Int) * 5) * (3927131387035799442573217042129947319966897667402571470711044384142416203125 : Int) = (796904418488727977363742147962624171108038620782607975555062934424811827168 : Int) * 5 * 3927131387035799442573217042129947319966897667402571470711044384142416203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH3)) = N3.frac (796904418488727977363742147962624171108038620782607975555062934424811827168) (3927131387035799442573217042129947319966897667402571470711044384142416203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3927131387035799442573217042129947319966897667402571470711044384142416203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3927131387035799442573217042129947319966897667402571470711044384142416203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (796904418488727977363742147962624171108038620782607975555062934424811827168 : Int) * 3927131387035799442573217042129947319966897667402571470711044384142416203125 = (796904418488727977363742147962624171108038620782607975555062934424811827168 : Int) * 3927131387035799442573217042129947319966897667402571470711044384142416203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH3)) = q11EdgeS005G013082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 2 3 q11EdgeS005G013082F02LogH3 q11EdgeS005G013082F02LogH2 q11EdgeS005G013082F02LogH3_exact hBridge32
theorem q11EdgeS005G013082F02LogH1_exact : hsum (q11EdgeS005G013082F02LogY ^ 2) 1 5 = q11EdgeS005G013082F02LogH1 := by
  have hBridge1 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge8 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogH1 = N3.frac (14742201922706472303522217995699205274184427511838095152070037302927624415613721138471152562196179021) (43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375) := by simp only [q11EdgeS005G013082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F02LogH2 = N3.frac (796904418488727977363742147962624171108038620782607975555062934424811827168) (3927131387035799442573217042129947319966897667402571470711044384142416203125) := by simp only [q11EdgeS005G013082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3927131387035799442573217042129947319966897667402571470711044384142416203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14563653360324048948605716903943974650655081346516305208459959593535068822231320732708990320530078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74684223201668227701849 : Int) * (796904418488727977363742147962624171108038620782607975555062934424811827168 : Int) * (14563653360324048948605716903943974650655081346516305208459959593535068822231320732708990320530078125 : Int) = (59516187460807784972167030585076874509782055107263314536692569797518531127466801920720747222033632 : Int) * 3708471126889569419304025 * 3927131387035799442573217042129947319966897667402571470711044384142416203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH2) = N3.frac (59516187460807784972167030585076874509782055107263314536692569797518531127466801920720747222033632) (14563653360324048948605716903943974650655081346516305208459959593535068822231320732708990320530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14563653360324048948605716903943974650655081346516305208459959593535068822231320732708990320530078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14563653360324048948605716903943974650655081346516305208459959593535068822231320732708990320530078125 + (59516187460807784972167030585076874509782055107263314536692569797518531127466801920720747222033632 : Int) * 3) * (43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375 : Int) = (14742201922706472303522217995699205274184427511838095152070037302927624415613721138471152562196179021 : Int) * 3 * 14563653360324048948605716903943974650655081346516305208459959593535068822231320732708990320530078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH2)) = N3.frac (14742201922706472303522217995699205274184427511838095152070037302927624415613721138471152562196179021) (43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14742201922706472303522217995699205274184427511838095152070037302927624415613721138471152562196179021 : Int) * 43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375 = (14742201922706472303522217995699205274184427511838095152070037302927624415613721138471152562196179021 : Int) * 43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH2)) = q11EdgeS005G013082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 1 4 q11EdgeS005G013082F02LogH2 q11EdgeS005G013082F02LogH1 q11EdgeS005G013082F02LogH2_exact hBridge32
theorem q11EdgeS005G013082F02LogH0_exact : hsum (q11EdgeS005G013082F02LogY ^ 2) 0 6 = q11EdgeS005G013082F02LogH0 := by
  have hBridge1 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge8 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082F02LogH0 = N3.frac (54375891288416481083748396352074599250108374065138709239106127485336345594322992829707141918898099242003046997534846982523068) (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125) := by simp only [q11EdgeS005G013082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082F02LogH1 = N3.frac (14742201922706472303522217995699205274184427511838095152070037302927624415613721138471152562196179021) (43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375) := by simp only [q11EdgeS005G013082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (74684223201668227701849 : Int) * (14742201922706472303522217995699205274184427511838095152070037302927624415613721138471152562196179021 : Int) * (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 : Int) = (367003299626490891744860667456986308558294486146255109345298000893826767268806455868857988121351399643912095654830605569943 : Int) * 3708471126889569419304025 * 43690960080972146845817150711831923951965244039548915625379878780605206466693962198126970961590234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH1) = N3.frac (367003299626490891744860667456986308558294486146255109345298000893826767268806455868857988121351399643912095654830605569943) (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 + (367003299626490891744860667456986308558294486146255109345298000893826767268806455868857988121351399643912095654830605569943 : Int) * 1) * (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 : Int) = (54375891288416481083748396352074599250108374065138709239106127485336345594322992829707141918898099242003046997534846982523068 : Int) * 1 * 54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH1)) = N3.frac (54375891288416481083748396352074599250108374065138709239106127485336345594322992829707141918898099242003046997534846982523068) (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54375891288416481083748396352074599250108374065138709239106127485336345594322992829707141918898099242003046997534846982523068 : Int) * 54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 = (54375891288416481083748396352074599250108374065138709239106127485336345594322992829707141918898099242003046997534846982523068 : Int) * 54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082F02LogY ^ 2) * q11EdgeS005G013082F02LogH1)) = q11EdgeS005G013082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 0 5 q11EdgeS005G013082F02LogH1 q11EdgeS005G013082F02LogH0 q11EdgeS005G013082F02LogH1_exact hBridge32
theorem q11EdgeS005G013082F02LogP0_exact : (q11EdgeS005G013082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F02LogP0 := by
  have hBridge1 : q11EdgeS005G013082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082F02LogP1_exact : (q11EdgeS005G013082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F02LogP1 := by
  have hBridge1 : q11EdgeS005G013082F02LogP1 = N3.frac (74684223201668227701849) (3708471126889569419304025) := by simp only [q11EdgeS005G013082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge10 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (74684223201668227701849 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1 * 3708471126889569419304025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02LogP0 * (q11EdgeS005G013082F02LogY ^ 2)) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74684223201668227701849 : Int) * 3708471126889569419304025 = (74684223201668227701849 : Int) * 3708471126889569419304025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F02LogP0 * (q11EdgeS005G013082F02LogY ^ 2)) = q11EdgeS005G013082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 0 q11EdgeS005G013082F02LogP0 q11EdgeS005G013082F02LogP1 q11EdgeS005G013082F02LogP0_exact hBridge19
theorem q11EdgeS005G013082F02LogP2_exact : (q11EdgeS005G013082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F02LogP2 := by
  have hBridge1 : q11EdgeS005G013082F02LogP2 = N3.frac (5577733195236598820069410521058816396038018801) (13752758098973592888914461207925200246315381200625) := by simp only [q11EdgeS005G013082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F02LogP1 = N3.frac (74684223201668227701849) (3708471126889569419304025) := by simp only [q11EdgeS005G013082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge10 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge9.trans hBridge8
  have hInt11 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13752758098973592888914461207925200246315381200625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74684223201668227701849 : Int) * (74684223201668227701849 : Int) * (13752758098973592888914461207925200246315381200625 : Int) = (5577733195236598820069410521058816396038018801 : Int) * 3708471126889569419304025 * 3708471126889569419304025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02LogP1 * (q11EdgeS005G013082F02LogY ^ 2)) = N3.frac (5577733195236598820069410521058816396038018801) (13752758098973592888914461207925200246315381200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13752758098973592888914461207925200246315381200625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13752758098973592888914461207925200246315381200625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5577733195236598820069410521058816396038018801 : Int) * 13752758098973592888914461207925200246315381200625 = (5577733195236598820069410521058816396038018801 : Int) * 13752758098973592888914461207925200246315381200625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F02LogP1 * (q11EdgeS005G013082F02LogY ^ 2)) = q11EdgeS005G013082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 1 q11EdgeS005G013082F02LogP1 q11EdgeS005G013082F02LogP2 q11EdgeS005G013082F02LogP1_exact hBridge19
theorem q11EdgeS005G013082F02LogP3_exact : (q11EdgeS005G013082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F02LogP3 := by
  have hBridge1 : q11EdgeS005G013082F02LogP3 = N3.frac (416568670912404252116736925730604521821733082714202927933223284463049) (51001706325140252500950870677012302856712956719513915204039537456395015625) := by simp only [q11EdgeS005G013082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F02LogP2 = N3.frac (5577733195236598820069410521058816396038018801) (13752758098973592888914461207925200246315381200625) := by simp only [q11EdgeS005G013082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge10 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge9.trans hBridge8
  have hInt11 : (13752758098973592888914461207925200246315381200625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (51001706325140252500950870677012302856712956719513915204039537456395015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5577733195236598820069410521058816396038018801 : Int) * (74684223201668227701849 : Int) * (51001706325140252500950870677012302856712956719513915204039537456395015625 : Int) = (416568670912404252116736925730604521821733082714202927933223284463049 : Int) * 13752758098973592888914461207925200246315381200625 * 3708471126889569419304025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02LogP2 * (q11EdgeS005G013082F02LogY ^ 2)) = N3.frac (416568670912404252116736925730604521821733082714202927933223284463049) (51001706325140252500950870677012302856712956719513915204039537456395015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51001706325140252500950870677012302856712956719513915204039537456395015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (51001706325140252500950870677012302856712956719513915204039537456395015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (416568670912404252116736925730604521821733082714202927933223284463049 : Int) * 51001706325140252500950870677012302856712956719513915204039537456395015625 = (416568670912404252116736925730604521821733082714202927933223284463049 : Int) * 51001706325140252500950870677012302856712956719513915204039537456395015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F02LogP2 * (q11EdgeS005G013082F02LogY ^ 2)) = q11EdgeS005G013082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 2 q11EdgeS005G013082F02LogP2 q11EdgeS005G013082F02LogP3 q11EdgeS005G013082F02LogP2_exact hBridge19
theorem q11EdgeS005G013082F02LogP4_exact : (q11EdgeS005G013082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F02LogP4 := by
  have hBridge1 : q11EdgeS005G013082F02LogP4 = N3.frac (31111107597244278210253945536442250813944067936975750631296971450013311715711567821229477601) (189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625) := by simp only [q11EdgeS005G013082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F02LogP3 = N3.frac (416568670912404252116736925730604521821733082714202927933223284463049) (51001706325140252500950870677012302856712956719513915204039537456395015625) := by simp only [q11EdgeS005G013082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge10 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge9.trans hBridge8
  have hInt11 : (51001706325140252500950870677012302856712956719513915204039537456395015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (416568670912404252116736925730604521821733082714202927933223284463049 : Int) * (74684223201668227701849 : Int) * (189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625 : Int) = (31111107597244278210253945536442250813944067936975750631296971450013311715711567821229477601 : Int) * 51001706325140252500950870677012302856712956719513915204039537456395015625 * 3708471126889569419304025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02LogP3 * (q11EdgeS005G013082F02LogY ^ 2)) = N3.frac (31111107597244278210253945536442250813944067936975750631296971450013311715711567821229477601) (189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31111107597244278210253945536442250813944067936975750631296971450013311715711567821229477601 : Int) * 189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625 = (31111107597244278210253945536442250813944067936975750631296971450013311715711567821229477601 : Int) * 189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F02LogP3 * (q11EdgeS005G013082F02LogY ^ 2)) = q11EdgeS005G013082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 3 q11EdgeS005G013082F02LogP3 q11EdgeS005G013082F02LogP4 q11EdgeS005G013082F02LogP3_exact hBridge19
theorem q11EdgeS005G013082F02LogP5_exact : (q11EdgeS005G013082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F02LogP5 := by
  have hBridge1 : q11EdgeS005G013082F02LogP5 = N3.frac (2323508903843707790306429983648453520087924309676111255273451304303712072763667150166599179584638894691971051784249) (701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625) := by simp only [q11EdgeS005G013082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F02LogP4 = N3.frac (31111107597244278210253945536442250813944067936975750631296971450013311715711567821229477601) (189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625) := by simp only [q11EdgeS005G013082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge10 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge9.trans hBridge8
  have hInt11 : (189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31111107597244278210253945536442250813944067936975750631296971450013311715711567821229477601 : Int) * (74684223201668227701849 : Int) * (701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625 : Int) = (2323508903843707790306429983648453520087924309676111255273451304303712072763667150166599179584638894691971051784249 : Int) * 189138355328883752579295024726545125333182874630081885824155319396559335353653516009207666500390625 * 3708471126889569419304025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02LogP4 * (q11EdgeS005G013082F02LogY ^ 2)) = N3.frac (2323508903843707790306429983648453520087924309676111255273451304303712072763667150166599179584638894691971051784249) (701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2323508903843707790306429983648453520087924309676111255273451304303712072763667150166599179584638894691971051784249 : Int) * 701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625 = (2323508903843707790306429983648453520087924309676111255273451304303712072763667150166599179584638894691971051784249 : Int) * 701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F02LogP4 * (q11EdgeS005G013082F02LogY ^ 2)) = q11EdgeS005G013082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 4 q11EdgeS005G013082F02LogP4 q11EdgeS005G013082F02LogP5 q11EdgeS005G013082F02LogP4_exact hBridge19
theorem q11EdgeS005G013082F02LogP6_exact : (q11EdgeS005G013082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F02LogP6 := by
  have hBridge1 : q11EdgeS005G013082F02LogP6 = N3.frac (173529457585726952445709091063675446720181709032695785024422253117869625282257551447816539029064055429414872261068136952846873080246376401) (2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625) := by simp only [q11EdgeS005G013082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F02LogP5 = N3.frac (2323508903843707790306429983648453520087924309676111255273451304303712072763667150166599179584638894691971051784249) (701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625) := by simp only [q11EdgeS005G013082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge10 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge9.trans hBridge8
  have hInt11 : (701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2323508903843707790306429983648453520087924309676111255273451304303712072763667150166599179584638894691971051784249 : Int) * (74684223201668227701849 : Int) * (2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625 : Int) = (173529457585726952445709091063675446720181709032695785024422253117869625282257551447816539029064055429414872261068136952846873080246376401 : Int) * 701414129724545327168877086813215752487663371155746157529361421875876867883820602257640051049048673277391362362078134765625 * 3708471126889569419304025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02LogP5 * (q11EdgeS005G013082F02LogY ^ 2)) = N3.frac (173529457585726952445709091063675446720181709032695785024422253117869625282257551447816539029064055429414872261068136952846873080246376401) (2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173529457585726952445709091063675446720181709032695785024422253117869625282257551447816539029064055429414872261068136952846873080246376401 : Int) * 2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625 = (173529457585726952445709091063675446720181709032695785024422253117869625282257551447816539029064055429414872261068136952846873080246376401 : Int) * 2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F02LogP5 * (q11EdgeS005G013082F02LogY ^ 2)) = q11EdgeS005G013082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02LogY ^ 2) 5 q11EdgeS005G013082F02LogP5 q11EdgeS005G013082F02LogP6 q11EdgeS005G013082F02LogP5_exact hBridge19
def q11EdgeS005G013082F02LogPositive : QI := ⟨((683576680537 : Rat) / 274877906944), ((2734306722193 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082F02LogPositive_exact : logPos q11EdgeS005G013082F02LogArgument q11EdgeS005G013082F02LogK = q11EdgeS005G013082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082F02LogArgument q11EdgeS005G013082F02LogK q11EdgeS005G013082F02LogDown q11EdgeS005G013082F02LogUp q11EdgeS005G013082F02LogY q11EdgeS005G013082F02LogH0 q11EdgeS005G013082F02LogP6 q11EdgeS005G013082F02LogPositive
    q11EdgeS005G013082F02LogDown_exact q11EdgeS005G013082F02LogUp_exact q11EdgeS005G013082F02LogY_exact q11EdgeS005G013082F02LogH0_exact q11EdgeS005G013082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F02LogDown = N3.frac (826227484069) (1099511627776) := by simp only [q11EdgeS005G013082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F02LogUp = N3.frac (413113742035) (549755813888) := by simp only [q11EdgeS005G013082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F02LogY = N3.frac (-273284143707) (1925739111845) := by simp only [q11EdgeS005G013082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082F02LogH0 = N3.frac (54375891288416481083748396352074599250108374065138709239106127485336345594322992829707141918898099242003046997534846982523068) (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125) := by simp only [q11EdgeS005G013082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F02LogP6 = N3.frac (173529457585726952445709091063675446720181709032695785024422253117869625282257551447816539029064055429414872261068136952846873080246376401) (2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625) := by simp only [q11EdgeS005G013082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (826227484069 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925739111845 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-273284143707 : Int) * 1 < (0 : Int) * 1925739111845 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082F02LogY) = N3.frac (273284143707) (1925739111845) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273284143707) (1925739111845))
  have hInt18 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-273284143707 : Int) * (54375891288416481083748396352074599250108374065138709239106127485336345594322992829707141918898099242003046997534846982523068 : Int) * (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 : Int) = (-14860068889059819000958343850911149349051051333341478794588367567926920404629181095848017150888391892340708466206187997512089432754533076 : Int) * 1925739111845 * 54008887988789990192003535684617612941550079578992454129760829484442518827054186373838283930776747842359134901880016376953125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0) = N3.frac (-14860068889059819000958343850911149349051051333341478794588367567926920404629181095848017150888391892340708466206187997512089432754533076) (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14860068889059819000958343850911149349051051333341478794588367567926920404629181095848017150888391892340708466206187997512089432754533076 : Int) * (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 : Int) = (-29720137778119638001916687701822298698102102666682957589176735135853840809258362191696034301776783784681416932412375995024178865509066152 : Int) * 1 * 104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) = N3.frac (-29720137778119638001916687701822298698102102666682957589176735135853840809258362191696034301776783784681416932412375995024178865509066152) (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5009182601095853096867273754130664463028745826556021980434916529215315723142203554540437622671003858053071800261388536291357919573001975042637176612071533203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (273284143707 : Int) * (173529457585726952445709091063675446720181709032695785024422253117869625282257551447816539029064055429414872261068136952846873080246376401 : Int) * (5009182601095853096867273754130664463028745826556021980434916529215315723142203554540437622671003858053071800261388536291357919573001975042637176612071533203125 : Int) = (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507 : Int) * 1925739111845 * 2601174048075851239354705849808093771400225037919392303079744654525496361520467207801152059625500521742025241231846803079468312761941537343994140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) = N3.frac (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507) (5009182601095853096867273754130664463028745826556021980434916529215315723142203554540437622671003858053071800261388536291357919573001975042637176612071533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1925739111845 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-273284143707 : Int) * (-273284143707 : Int) * (3708471126889569419304025 : Int) = (74684223201668227701849 : Int) * 1925739111845 * 1925739111845 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) = N3.frac (74684223201668227701849) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082F02LogY ^ 2) = (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogY) := pow_two q11EdgeS005G013082F02LogY
  have hBridge39 : (q11EdgeS005G013082F02LogY ^ 2) = N3.frac (74684223201668227701849) (3708471126889569419304025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3708471126889569419304025 - (74684223201668227701849 : Int) * 1) * (3708471126889569419304025 : Int) = (3633786903687901191602176 : Int) * 1 * 3708471126889569419304025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2)) = N3.frac (3633786903687901191602176) (3708471126889569419304025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5009182601095853096867273754130664463028745826556021980434916529215315723142203554540437622671003858053071800261388536291357919573001975042637176612071533203125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3708471126889569419304025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4908303586904381452553507322159525140439716159959396068798005033498865984284413255326005497504770826481727972466331823477472669407358684574151134412800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3633786903687901191602176 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507 : Int) * 3708471126889569419304025 * (4908303586904381452553507322159525140439716159959396068798005033498865984284413255326005497504770826481727972466331823477472669407358684574151134412800000000000 : Int) = (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507 : Int) * 5009182601095853096867273754130664463028745826556021980434916529215315723142203554540437622671003858053071800261388536291357919573001975042637176612071533203125 * (3633786903687901191602176 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))) = N3.frac (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507) (4908303586904381452553507322159525140439716159959396068798005033498865984284413255326005497504770826481727972466331823477472669407358684574151134412800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4908303586904381452553507322159525140439716159959396068798005033498865984284413255326005497504770826481727972466331823477472669407358684574151134412800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507 : Int) * (2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000 : Int) = (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507 : Int) * 1 * 4908303586904381452553507322159525140439716159959396068798005033498865984284413255326005497504770826481727972466331823477472669407358684574151134412800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2)))) = N3.frac (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507) (2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G013082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G013082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G013082F02LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((413113742035 : Int) * 1099511627776 - (826227484069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082F02LogUp - q11EdgeS005G013082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (826227484069 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (826227484069 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (826227484069 : Int) = (1 : Int) * 1099511627776 * (826227484069 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F02LogUp - q11EdgeS005G013082F02LogDown) / q11EdgeS005G013082F02LogDown) = N3.frac (1) (826227484069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (37793937619163737184662006380628343581385814431687349729744638757941268078989982066010242330786735363909305387990755040776539554436661871220963734978560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-29720137778119638001916687701822298698102102666682957589176735135853840809258362191696034301776783784681416932412375995024178865509066152 : Int) * 2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000 - (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507 : Int) * 104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625) * (37793937619163737184662006380628343581385814431687349729744638757941268078989982066010242330786735363909305387990755040776539554436661871220963734978560000000000 : Int) = (-10799664744123429751115065220131975215591348896670781238391907962031427192055519339593689224596492267191603680816788474359999728771798719308525924836125665975683 : Int) * 104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 * 2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) = N3.frac (-10799664744123429751115065220131975215591348896670781238391907962031427192055519339593689224596492267191603680816788474359999728771798719308525924836125665975683) (37793937619163737184662006380628343581385814431687349729744638757941268078989982066010242330786735363909305387990755040776539554436661871220963734978560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37793937619163737184662006380628343581385814431687349729744638757941268078989982066010242330786735363909305387990755040776539554436661871220963734978560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-10799664744123429751115065220131975215591348896670781238391907962031427192055519339593689224596492267191603680816788474359999728771798719308525924836125665975683 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 37793937619163737184662006380628343581385814431687349729744638757941268078989982066010242330786735363909305387990755040776539554436661871220963734978560000000000) * (1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 : Int) = (4589227561904480282085991757322887657612462238812296793135546589551638448100460430236433929950725740762819860082791543788881257298115405778667702184190147290309573254121 : Int) * 37793937619163737184662006380628343581385814431687349729744638757941268078989982066010242330786735363909305387990755040776539554436661871220963734978560000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) + ((q11EdgeS005G013082F02LogK : Rat) * L2.lo)) = N3.frac (4589227561904480282085991757322887657612462238812296793135546589551638448100460430236433929950725740762819860082791543788881257298115405778667702184190147290309573254121) (1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-29720137778119638001916687701822298698102102666682957589176735135853840809258362191696034301776783784681416932412375995024178865509066152 : Int) * 2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000 + (47422849224255565744236318357761830269085559988444094876227389525712611485326713127251040963390115573680427545916792760340561945627640471336897458507 : Int) * 104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625) * (188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000 : Int) = (-53998323713314029975039968976047483050861422621914729953739149199218117973317854529228132301385801027595940605737156529728812558766547056915972991594746121268337 : Int) * 104007027987268524028575149830395285974504628146038000135802522153640825450966020025244438040512949850922200515468963958507765664697265625 * 2454151793452190726276753661079762570219858079979698034399002516749432992142206627663002748752385413240863986233165911738736334703679342287075567206400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) = N3.frac (-53998323713314029975039968976047483050861422621914729953739149199218117973317854529228132301385801027595940605737156529728812558766547056915972991594746121268337) (188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (826227484069 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-53998323713314029975039968976047483050861422621914729953739149199218117973317854529228132301385801027595940605737156529728812558766547056915972991594746121268337 : Int) * 826227484069 + (1 : Int) * 188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000) * (188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000 : Int) = (-53998323713085316101755117768330147786605500599508040741482957546069182092939382678915252425486559578231511067087966679281814265106492757016116885303546121268337 : Int) * 188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000 * 826227484069 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) + ((q11EdgeS005G013082F02LogUp - q11EdgeS005G013082F02LogDown) / q11EdgeS005G013082F02LogDown)) = N3.frac (-53998323713085316101755117768330147786605500599508040741482957546069182092939382678915252425486559578231511067087966679281814265106492757016116885303546121268337) (188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-53998323713085316101755117768330147786605500599508040741482957546069182092939382678915252425486559578231511067087966679281814265106492757016116885303546121268337 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000) * (1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 : Int) = (4589227561978033335353336357759538077876568527986695546281096380105561308080275926273660678574511887237885408750874653161892687830462241133570471031512563755490210702359 : Int) * 188969688095818685923310031903141717906929072158436748648723193789706340394949910330051211653933676819546526939953775203882697772183309356104818674892800000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) + ((q11EdgeS005G013082F02LogUp - q11EdgeS005G013082F02LogDown) / q11EdgeS005G013082F02LogDown)) + ((q11EdgeS005G013082F02LogK : Rat) * L2.hi)) = N3.frac (4589227561978033335353336357759538077876568527986695546281096380105561308080275926273660678574511887237885408750874653161892687830462241133570471031512563755490210702359) (1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2734306722148 : Int) * 1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 ≤ (4589227561904480282085991757322887657612462238812296793135546589551638448100460430236433929950725740762819860082791543788881257298115405778667702184190147290309573254121 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4589227561904480282085991757322887657612462238812296793135546589551638448100460430236433929950725740762819860082791543788881257298115405778667702184190147290309573254121 : Int) * 1099511627776 < ((2734306722148 : Int)+1) * 1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) + ((q11EdgeS005G013082F02LogK : Rat) * L2.lo))) = N3.frac (2734306722148) 1099511627776 := root129_rdn_cert (2734306722148 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2734306722193 : Int)-1) * 1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 < (4589227561978033335353336357759538077876568527986695546281096380105561308080275926273660678574511887237885408750874653161892687830462241133570471031512563755490210702359 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (4589227561978033335353336357759538077876568527986695546281096380105561308080275926273660678574511887237885408750874653161892687830462241133570471031512563755490210702359 : Int) * 1099511627776 ≤ (2734306722193 : Int) * 1845407110310729354719824530304118338934854220297233873522687439352600980419432718066906363807946062690884052147986085975416970431477630430711119872000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) + ((q11EdgeS005G013082F02LogUp - q11EdgeS005G013082F02LogDown) / q11EdgeS005G013082F02LogDown)) + ((q11EdgeS005G013082F02LogK : Rat) * L2.hi))) = N3.frac (2734306722193) 1099511627776 := root129_rup_cert (2734306722193 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082F02LogPositive.lo = N3.frac (683576680537) (274877906944) := by simp only [q11EdgeS005G013082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082F02LogPositive.hi = N3.frac (2734306722193) (1099511627776) := by simp only [q11EdgeS005G013082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2734306722148 : Int) * 274877906944 = (683576680537 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) + ((q11EdgeS005G013082F02LogK : Rat) * L2.lo))) = q11EdgeS005G013082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2734306722193 : Int) * 1099511627776 = (2734306722193 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082F02LogY * q11EdgeS005G013082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082F02LogY) * q11EdgeS005G013082F02LogP6) / ((1 : Rat) - (q11EdgeS005G013082F02LogY ^ 2))))) + ((q11EdgeS005G013082F02LogUp - q11EdgeS005G013082F02LogDown) / q11EdgeS005G013082F02LogDown)) + ((q11EdgeS005G013082F02LogK : Rat) * L2.hi))) = q11EdgeS005G013082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082F02LogValue : QI := ⟨((683576680537 : Rat) / 274877906944), ((2734306722193 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082F02LogValue_exact : logI q11EdgeS005G013082F02LogArgument = q11EdgeS005G013082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082F02LogArgument q11EdgeS005G013082F02LogK q11EdgeS005G013082F02LogPositive q11EdgeS005G013082F02LogValue q11EdgeS005G013082F02LogK_exact q11EdgeS005G013082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F02LogArgument = N3.frac (545898104847957854695549199344540190076761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (545898104847957854695549199344540190076761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F02LogPositive.lo = N3.frac (683576680537) (274877906944) := by simp only [q11EdgeS005G013082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082F02LogPositive.hi = N3.frac (2734306722193) (1099511627776) := by simp only [q11EdgeS005G013082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082F02LogValue.lo = N3.frac (683576680537) (274877906944) := by simp only [q11EdgeS005G013082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082F02LogValue.hi = N3.frac (2734306722193) (1099511627776) := by simp only [q11EdgeS005G013082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (683576680537 : Int) * 274877906944 = (683576680537 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082F02LogPositive.lo = q11EdgeS005G013082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2734306722193 : Int) * 1099511627776 = (2734306722193 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082F02LogPositive.hi = q11EdgeS005G013082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082F02AtanMagnitude : Rat := ((700433457956157862181 : Rat) / 235140544831250000000)
def q11EdgeS005G013082F02AtanReduced : Rat := ((235140544831250000000 : Rat) / 700433457956157862181)
def q11EdgeS005G013082F02AtanRatio : Rat := ((240128721368842137819 : Rat) / 3036874376655881448724)
def q11EdgeS005G013082F02AtanDown : Rat := ((169803699 : Rat) / 2147483648)
def q11EdgeS005G013082F02AtanUp : Rat := ((86939493889 : Rat) / 1099511627776)
def q11EdgeS005G013082F02AtanIndex : Nat := 1
theorem q11EdgeS005G013082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082F02AtanArgument = q11EdgeS005G013082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082F02AtanArgument = N3.frac (700433457956157862181) (235140544831250000000) := by simp only [q11EdgeS005G013082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 235140544831250000000 ≤ (700433457956157862181 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082F02AtanMagnitude = N3.frac (700433457956157862181) (235140544831250000000) := by simp only [q11EdgeS005G013082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (700433457956157862181 : Int) * 235140544831250000000 = (700433457956157862181 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082F02AtanArgument = q11EdgeS005G013082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082F02AtanMagnitude = q11EdgeS005G013082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G013082F02AtanMagnitude = N3.frac (700433457956157862181) (235140544831250000000) := by simp only [q11EdgeS005G013082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 235140544831250000000 < (700433457956157862181 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 235140544831250000000 * (700433457956157862181 : Int) = (235140544831250000000 : Int) * 1 * (700433457956157862181 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G013082F02AtanMagnitude) = N3.frac (235140544831250000000) (700433457956157862181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G013082F02AtanReduced = N3.frac (235140544831250000000) (700433457956157862181) := by simp only [q11EdgeS005G013082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (235140544831250000000 : Int) * 700433457956157862181 = (235140544831250000000 : Int) * 700433457956157862181 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G013082F02AtanMagnitude) = q11EdgeS005G013082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G013082F02AtanIndex_exact : atIdx q11EdgeS005G013082F02AtanReduced = q11EdgeS005G013082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G013082F02AtanReduced = N3.frac (235140544831250000000) (700433457956157862181) := by simp only [q11EdgeS005G013082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (700433457956157862181 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 700433457956157862181 ≤ (235140544831250000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (700433457956157862181 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (235140544831250000000 : Int) * 8 < (3 : Int) * 700433457956157862181 := by decide +kernel
  have hBridge25 : q11EdgeS005G013082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G013082F02AtanIndex]
theorem q11EdgeS005G013082F02AtanRatio_exact : (q11EdgeS005G013082F02AtanReduced - (q11EdgeS005G013082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082F02AtanReduced * ((q11EdgeS005G013082F02AtanIndex : Rat) / 4)) = q11EdgeS005G013082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G013082F02AtanReduced = N3.frac (235140544831250000000) (700433457956157862181) := by simp only [q11EdgeS005G013082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G013082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G013082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2801733831824631448724 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((235140544831250000000 : Int) * 4 - (1 : Int) * 700433457956157862181) * (2801733831824631448724 : Int) = (240128721368842137819 : Int) * 700433457956157862181 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082F02AtanReduced - ((q11EdgeS005G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (240128721368842137819) (2801733831824631448724) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (235140544831250000000 : Int) * (1 : Int) * (700433457956157862181 : Int) = (58785136207812500000 : Int) * 700433457956157862181 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082F02AtanReduced * ((q11EdgeS005G013082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (58785136207812500000) (700433457956157862181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 700433457956157862181 + (58785136207812500000 : Int) * 1) * (700433457956157862181 : Int) = (759218594163970362181 : Int) * 1 * 700433457956157862181 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082F02AtanReduced * ((q11EdgeS005G013082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (759218594163970362181) (700433457956157862181) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2801733831824631448724 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (700433457956157862181 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3036874376655881448724 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (759218594163970362181 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (240128721368842137819 : Int) * 700433457956157862181 * (3036874376655881448724 : Int) = (240128721368842137819 : Int) * 2801733831824631448724 * (759218594163970362181 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082F02AtanReduced - ((q11EdgeS005G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F02AtanReduced * ((q11EdgeS005G013082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (240128721368842137819) (3036874376655881448724) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082F02AtanRatio = N3.frac (240128721368842137819) (3036874376655881448724) := by simp only [q11EdgeS005G013082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3036874376655881448724 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3036874376655881448724 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (240128721368842137819 : Int) * 3036874376655881448724 = (240128721368842137819 : Int) * 3036874376655881448724 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082F02AtanReduced - ((q11EdgeS005G013082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082F02AtanReduced * ((q11EdgeS005G013082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082F02AtanDown_exact : rdn q11EdgeS005G013082F02AtanRatio = q11EdgeS005G013082F02AtanDown := by
  have hBridge1 : q11EdgeS005G013082F02AtanRatio = N3.frac (240128721368842137819) (3036874376655881448724) := by simp only [q11EdgeS005G013082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3036874376655881448724 : Nat) := by decide +kernel
  have hInt3 : (86939493888 : Int) * 3036874376655881448724 ≤ (240128721368842137819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (240128721368842137819 : Int) * 1099511627776 < ((86939493888 : Int)+1) * 3036874376655881448724 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082F02AtanRatio) = N3.frac (86939493888) 1099511627776 := root129_rdn_cert (86939493888 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86939493888 : Int) * 2147483648 = (169803699 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082F02AtanRatio) = q11EdgeS005G013082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082F02AtanUp_exact : rup q11EdgeS005G013082F02AtanRatio = q11EdgeS005G013082F02AtanUp := by
  have hBridge1 : q11EdgeS005G013082F02AtanRatio = N3.frac (240128721368842137819) (3036874376655881448724) := by simp only [q11EdgeS005G013082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3036874376655881448724 : Nat) := by decide +kernel
  have hInt3 : ((86939493889 : Int)-1) * 3036874376655881448724 < (240128721368842137819 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (240128721368842137819 : Int) * 1099511627776 ≤ (86939493889 : Int) * 3036874376655881448724 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082F02AtanRatio) = N3.frac (86939493889) 1099511627776 := root129_rup_cert (86939493889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082F02AtanUp = N3.frac (86939493889) (1099511627776) := by simp only [q11EdgeS005G013082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86939493889 : Int) * 1099511627776 = (86939493889 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082F02AtanRatio) = q11EdgeS005G013082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082F02AtanH0 : Rat := ((801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293 : Rat) / (385 * 2 ^ 310))
def q11EdgeS005G013082F02AtanH1 : Rat := ((173490090865880554731413780721721056255765644791419020997727336664704718223241 : Rat) / (1155 * 2 ^ 248))
def q11EdgeS005G013082F02AtanH2 : Rat := ((7518574293406384853213636352279154493653174880583024529973 : Rat) / (385 * 2 ^ 186))
def q11EdgeS005G013082F02AtanH3 : Rat := ((232812313616808455879676644237705134071 : Rat) / (77 * 2 ^ 124))
def q11EdgeS005G013082F02AtanH4 : Rat := ((50469046536954523535 : Rat) / 456556915824311402496)
def q11EdgeS005G013082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082F02AtanP1 : Rat := ((28833296194082601 : Rat) / 4611686018427387904)
def q11EdgeS005G013082F02AtanP2 : Rat := ((831358969415698203833848010925201 : Rat) / (1 * 2 ^ 124))
def q11EdgeS005G013082F02AtanP3 : Rat := ((23970819408770084506687832149118948091535426527801 : Rat) / (1 * 2 ^ 186))
def q11EdgeS005G013082F02AtanP4 : Rat := ((691157736027931821481724456001639128084301351551520126256016890401 : Rat) / (1 * 2 ^ 248))
def q11EdgeS005G013082F02AtanP5 : Rat := ((19928355719724913586174136394174993851344756064458392627231518389547741684958013001 : Rat) / (1 * 2 ^ 310))
def q11EdgeS005G013082F02AtanP6 : Rat := ((574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601 : Rat) / (1 * 2 ^ 372))
theorem q11EdgeS005G013082F02AtanH6_exact : hsum (-q11EdgeS005G013082F02AtanDown ^ 2) 6 0 = q11EdgeS005G013082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge8 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (-28833296194082601) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28833296194082601) (4611686018427387904))
  have hBridge10 : q11EdgeS005G013082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082F02AtanH5_exact : hsum (-q11EdgeS005G013082F02AtanDown ^ 2) 5 1 = q11EdgeS005G013082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge8 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (-28833296194082601) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28833296194082601) (4611686018427387904))
  have hBridge10 : q11EdgeS005G013082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-28833296194082601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4611686018427387904 * 1 := by decide +kernel
  have hBridge24 : ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH6)) = q11EdgeS005G013082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F02AtanDown ^ 2) 5 0 q11EdgeS005G013082F02AtanH6 q11EdgeS005G013082F02AtanH5 q11EdgeS005G013082F02AtanH6_exact hBridge33
theorem q11EdgeS005G013082F02AtanH4_exact : hsum (-q11EdgeS005G013082F02AtanDown ^ 2) 4 2 = q11EdgeS005G013082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge8 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (-28833296194082601) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28833296194082601) (4611686018427387904))
  have hBridge10 : q11EdgeS005G013082F02AtanH4 = N3.frac (50469046536954523535) (456556915824311402496) := by simp only [q11EdgeS005G013082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (50728546202701266944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-28833296194082601 : Int) * (1 : Int) * (50728546202701266944 : Int) = (-28833296194082601 : Int) * 4611686018427387904 * 11 := by decide +kernel
  have hBridge24 : ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH5) = N3.frac (-28833296194082601) (50728546202701266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50728546202701266944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (456556915824311402496 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 50728546202701266944 + (-28833296194082601 : Int) * 9) * (456556915824311402496 : Int) = (50469046536954523535 : Int) * 9 * 50728546202701266944 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH5)) = N3.frac (50469046536954523535) (456556915824311402496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (456556915824311402496 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (456556915824311402496 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (50469046536954523535 : Int) * 456556915824311402496 = (50469046536954523535 : Int) * 456556915824311402496 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH5)) = q11EdgeS005G013082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F02AtanDown ^ 2) 4 1 q11EdgeS005G013082F02AtanH5 q11EdgeS005G013082F02AtanH4 q11EdgeS005G013082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_82e3b1c0fba11f18 : q11EdgeS005G013082F02AtanH3 = N3.frac (232812313616808455879676644237705134071) (((77 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanH3_exact : hsum (-q11EdgeS005G013082F02AtanDown ^ 2) 3 3 = q11EdgeS005G013082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge8 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (-28833296194082601) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28833296194082601) (4611686018427387904))
  have hBridge10 : q11EdgeS005G013082F02AtanH3 = N3.frac (232812313616808455879676644237705134071) (((77 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_82e3b1c0fba11f18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F02AtanH4 = N3.frac (50469046536954523535) (456556915824311402496) := by simp only [q11EdgeS005G013082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (456556915824311402496 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28833296194082601 : Int) * (50469046536954523535 : Int) * (((11 * 2 ^ 124 : Nat) : Int) : Int) = (-161687663048105393056199767376501615 : Int) * 4611686018427387904 * 456556915824311402496 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH4) = N3.frac (-161687663048105393056199767376501615) (((11 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 124 : Nat) : Int) + (-161687663048105393056199767376501615 : Int) * 7) * (((77 * 2 ^ 124 : Nat) : Int) : Int) = (232812313616808455879676644237705134071 : Int) * 7 * ((11 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH4)) = N3.frac (232812313616808455879676644237705134071) (((77 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (232812313616808455879676644237705134071 : Int) * ((77 * 2 ^ 124 : Nat) : Int) = (232812313616808455879676644237705134071 : Int) * ((77 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH4)) = q11EdgeS005G013082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F02AtanDown ^ 2) 3 2 q11EdgeS005G013082F02AtanH4 q11EdgeS005G013082F02AtanH3 q11EdgeS005G013082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a60b480b75d1c89e : q11EdgeS005G013082F02AtanH2 = N3.frac (7518574293406384853213636352279154493653174880583024529973) (((385 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanH2_exact : hsum (-q11EdgeS005G013082F02AtanDown ^ 2) 2 4 = q11EdgeS005G013082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge8 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (-28833296194082601) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28833296194082601) (4611686018427387904))
  have hBridge10 : q11EdgeS005G013082F02AtanH2 = N3.frac (7518574293406384853213636352279154493653174880583024529973) (((385 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_a60b480b75d1c89e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F02AtanH3 = N3.frac (232812313616808455879676644237705134071) (((77 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_82e3b1c0fba11f18
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-28833296194082601 : Int) * (232812313616808455879676644237705134071 : Int) * (((77 * 2 ^ 186 : Nat) : Int) : Int) = (-6712746396143088155259559503513832643994302707553398671 : Int) * 4611686018427387904 * ((77 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH3) = N3.frac (-6712746396143088155259559503513832643994302707553398671) (((77 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 186 : Nat) : Int) + (-6712746396143088155259559503513832643994302707553398671 : Int) * 5) * (((385 * 2 ^ 186 : Nat) : Int) : Int) = (7518574293406384853213636352279154493653174880583024529973 : Int) * 5 * ((77 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH3)) = N3.frac (7518574293406384853213636352279154493653174880583024529973) (((385 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (7518574293406384853213636352279154493653174880583024529973 : Int) * ((385 * 2 ^ 186 : Nat) : Int) = (7518574293406384853213636352279154493653174880583024529973 : Int) * ((385 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH3)) = q11EdgeS005G013082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F02AtanDown ^ 2) 2 3 q11EdgeS005G013082F02AtanH3 q11EdgeS005G013082F02AtanH2 q11EdgeS005G013082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0a43e44e5a0b9d96 : q11EdgeS005G013082F02AtanH1 = N3.frac (173490090865880554731413780721721056255765644791419020997727336664704718223241) (((1155 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanH1_exact : hsum (-q11EdgeS005G013082F02AtanDown ^ 2) 1 5 = q11EdgeS005G013082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge8 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (-28833296194082601) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28833296194082601) (4611686018427387904))
  have hBridge10 : q11EdgeS005G013082F02AtanH1 = N3.frac (173490090865880554731413780721721056255765644791419020997727336664704718223241) (((1155 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_0a43e44e5a0b9d96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F02AtanH2 = N3.frac (7518574293406384853213636352279154493653174880583024529973) (((385 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_a60b480b75d1c89e
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-28833296194082601 : Int) * (7518574293406384853213636352279154493653174880583024529973 : Int) * (((385 * 2 ^ 248 : Nat) : Int) : Int) = (-216785279559001597438673650500330888063722694880661171579390178231962299773 : Int) * 4611686018427387904 * ((385 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH2) = N3.frac (-216785279559001597438673650500330888063722694880661171579390178231962299773) (((385 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 248 : Nat) : Int) + (-216785279559001597438673650500330888063722694880661171579390178231962299773 : Int) * 3) * (((1155 * 2 ^ 248 : Nat) : Int) : Int) = (173490090865880554731413780721721056255765644791419020997727336664704718223241 : Int) * 3 * ((385 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH2)) = N3.frac (173490090865880554731413780721721056255765644791419020997727336664704718223241) (((1155 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (173490090865880554731413780721721056255765644791419020997727336664704718223241 : Int) * ((1155 * 2 ^ 248 : Nat) : Int) = (173490090865880554731413780721721056255765644791419020997727336664704718223241 : Int) * ((1155 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH2)) = q11EdgeS005G013082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F02AtanDown ^ 2) 1 4 q11EdgeS005G013082F02AtanH2 q11EdgeS005G013082F02AtanH1 q11EdgeS005G013082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_79cf383cf66bc398 : q11EdgeS005G013082F02AtanH0 = N3.frac (801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293) (((385 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanH0_exact : hsum (-q11EdgeS005G013082F02AtanDown ^ 2) 0 6 = q11EdgeS005G013082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge8 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (-28833296194082601) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28833296194082601) (4611686018427387904))
  have hBridge10 : q11EdgeS005G013082F02AtanH0 = N3.frac (801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293) (((385 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_79cf383cf66bc398
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082F02AtanH1 = N3.frac (173490090865880554731413780721721056255765644791419020997727336664704718223241) (((1155 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_0a43e44e5a0b9d96
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-28833296194082601 : Int) * (173490090865880554731413780721721056255765644791419020997727336664704718223241 : Int) * (((385 * 2 ^ 310 : Nat) : Int) : Int) = (-1667430392224746139397164751874706604723474112496053493339464567152540160605286147358237309947 : Int) * 4611686018427387904 * ((1155 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH1) = N3.frac (-1667430392224746139397164751874706604723474112496053493339464567152540160605286147358237309947) (((385 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 310 : Nat) : Int) + (-1667430392224746139397164751874706604723474112496053493339464567152540160605286147358237309947 : Int) * 1) * (((385 * 2 ^ 310 : Nat) : Int) : Int) = (801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293 : Int) * 1 * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH1)) = N3.frac (801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293) (((385 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293 : Int) * ((385 * 2 ^ 310 : Nat) : Int) = (801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293 : Int) * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082F02AtanDown ^ 2)) * q11EdgeS005G013082F02AtanH1)) = q11EdgeS005G013082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082F02AtanDown ^ 2) 0 5 q11EdgeS005G013082F02AtanH1 q11EdgeS005G013082F02AtanH0 q11EdgeS005G013082F02AtanH1_exact hBridge33
theorem q11EdgeS005G013082F02AtanP0_exact : (q11EdgeS005G013082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G013082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082F02AtanP1_exact : (q11EdgeS005G013082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G013082F02AtanP1 = N3.frac (28833296194082601) (4611686018427387904) := by simp only [q11EdgeS005G013082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge10 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (28833296194082601 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 1 * 4611686018427387904 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082F02AtanP0 * (q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28833296194082601 : Int) * 4611686018427387904 = (28833296194082601 : Int) * 4611686018427387904 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082F02AtanP0 * (q11EdgeS005G013082F02AtanDown ^ 2)) = q11EdgeS005G013082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02AtanDown ^ 2) 0 q11EdgeS005G013082F02AtanP0 q11EdgeS005G013082F02AtanP1 q11EdgeS005G013082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_38dd4be4dd21cb44 : q11EdgeS005G013082F02AtanP2 = N3.frac (831358969415698203833848010925201) (((1 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanP2_exact : (q11EdgeS005G013082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G013082F02AtanP2 = N3.frac (831358969415698203833848010925201) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_38dd4be4dd21cb44
  have hBridge2 : q11EdgeS005G013082F02AtanP1 = N3.frac (28833296194082601) (4611686018427387904) := by simp only [q11EdgeS005G013082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge10 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28833296194082601 : Int) * (28833296194082601 : Int) * (((1 * 2 ^ 124 : Nat) : Int) : Int) = (831358969415698203833848010925201 : Int) * 4611686018427387904 * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G013082F02AtanP1 * (q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (831358969415698203833848010925201) (((1 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (831358969415698203833848010925201 : Int) * ((1 * 2 ^ 124 : Nat) : Int) = (831358969415698203833848010925201 : Int) * ((1 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F02AtanP1 * (q11EdgeS005G013082F02AtanDown ^ 2)) = q11EdgeS005G013082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02AtanDown ^ 2) 1 q11EdgeS005G013082F02AtanP1 q11EdgeS005G013082F02AtanP2 q11EdgeS005G013082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f97912e60b97016 : q11EdgeS005G013082F02AtanP3 = N3.frac (23970819408770084506687832149118948091535426527801) (((1 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanP3_exact : (q11EdgeS005G013082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G013082F02AtanP3 = N3.frac (23970819408770084506687832149118948091535426527801) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_7f97912e60b97016
  have hBridge2 : q11EdgeS005G013082F02AtanP2 = N3.frac (831358969415698203833848010925201) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_38dd4be4dd21cb44
  have hBridge3 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge10 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (831358969415698203833848010925201 : Int) * (28833296194082601 : Int) * (((1 * 2 ^ 186 : Nat) : Int) : Int) = (23970819408770084506687832149118948091535426527801 : Int) * ((1 * 2 ^ 124 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G013082F02AtanP2 * (q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (23970819408770084506687832149118948091535426527801) (((1 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23970819408770084506687832149118948091535426527801 : Int) * ((1 * 2 ^ 186 : Nat) : Int) = (23970819408770084506687832149118948091535426527801 : Int) * ((1 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F02AtanP2 * (q11EdgeS005G013082F02AtanDown ^ 2)) = q11EdgeS005G013082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02AtanDown ^ 2) 2 q11EdgeS005G013082F02AtanP2 q11EdgeS005G013082F02AtanP3 q11EdgeS005G013082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8c23ae8021c83e3a : q11EdgeS005G013082F02AtanP4 = N3.frac (691157736027931821481724456001639128084301351551520126256016890401) (((1 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanP4_exact : (q11EdgeS005G013082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G013082F02AtanP4 = N3.frac (691157736027931821481724456001639128084301351551520126256016890401) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_8c23ae8021c83e3a
  have hBridge2 : q11EdgeS005G013082F02AtanP3 = N3.frac (23970819408770084506687832149118948091535426527801) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_7f97912e60b97016
  have hBridge3 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge10 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23970819408770084506687832149118948091535426527801 : Int) * (28833296194082601 : Int) * (((1 * 2 ^ 248 : Nat) : Int) : Int) = (691157736027931821481724456001639128084301351551520126256016890401 : Int) * ((1 * 2 ^ 186 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G013082F02AtanP3 * (q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (691157736027931821481724456001639128084301351551520126256016890401) (((1 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691157736027931821481724456001639128084301351551520126256016890401 : Int) * ((1 * 2 ^ 248 : Nat) : Int) = (691157736027931821481724456001639128084301351551520126256016890401 : Int) * ((1 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F02AtanP3 * (q11EdgeS005G013082F02AtanDown ^ 2)) = q11EdgeS005G013082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02AtanDown ^ 2) 3 q11EdgeS005G013082F02AtanP3 q11EdgeS005G013082F02AtanP4 q11EdgeS005G013082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c236e412cfdb1bbc : q11EdgeS005G013082F02AtanP5 = N3.frac (19928355719724913586174136394174993851344756064458392627231518389547741684958013001) (((1 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanP5_exact : (q11EdgeS005G013082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G013082F02AtanP5 = N3.frac (19928355719724913586174136394174993851344756064458392627231518389547741684958013001) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_c236e412cfdb1bbc
  have hBridge2 : q11EdgeS005G013082F02AtanP4 = N3.frac (691157736027931821481724456001639128084301351551520126256016890401) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_8c23ae8021c83e3a
  have hBridge3 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge10 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (691157736027931821481724456001639128084301351551520126256016890401 : Int) * (28833296194082601 : Int) * (((1 * 2 ^ 310 : Nat) : Int) : Int) = (19928355719724913586174136394174993851344756064458392627231518389547741684958013001 : Int) * ((1 * 2 ^ 248 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G013082F02AtanP4 * (q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (19928355719724913586174136394174993851344756064458392627231518389547741684958013001) (((1 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19928355719724913586174136394174993851344756064458392627231518389547741684958013001 : Int) * ((1 * 2 ^ 310 : Nat) : Int) = (19928355719724913586174136394174993851344756064458392627231518389547741684958013001 : Int) * ((1 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F02AtanP4 * (q11EdgeS005G013082F02AtanDown ^ 2)) = q11EdgeS005G013082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02AtanDown ^ 2) 4 q11EdgeS005G013082F02AtanP4 q11EdgeS005G013082F02AtanP5 q11EdgeS005G013082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fb513da23db36f28 : q11EdgeS005G013082F02AtanP6 = N3.frac (574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601) (((1 * 2 ^ 372 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanP6_exact : (q11EdgeS005G013082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G013082F02AtanP6 = N3.frac (574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_fb513da23db36f28
  have hBridge2 : q11EdgeS005G013082F02AtanP5 = N3.frac (19928355719724913586174136394174993851344756064458392627231518389547741684958013001) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_c236e412cfdb1bbc
  have hBridge3 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (169803699 : Int) * (169803699 : Int) * (4611686018427387904 : Int) = (28833296194082601 : Int) * 2147483648 * 2147483648 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) = N3.frac (28833296194082601) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082F02AtanDown ^ 2) = (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanDown) := pow_two q11EdgeS005G013082F02AtanDown
  have hBridge10 : (q11EdgeS005G013082F02AtanDown ^ 2) = N3.frac (28833296194082601) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19928355719724913586174136394174993851344756064458392627231518389547741684958013001 : Int) * (28833296194082601 : Int) * (((1 * 2 ^ 372 : Nat) : Int) : Int) = (574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601 : Int) * ((1 * 2 ^ 310 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS005G013082F02AtanP5 * (q11EdgeS005G013082F02AtanDown ^ 2)) = N3.frac (574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601) (((1 * 2 ^ 372 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601 : Int) * ((1 * 2 ^ 372 : Nat) : Int) = (574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601 : Int) * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082F02AtanP5 * (q11EdgeS005G013082F02AtanDown ^ 2)) = q11EdgeS005G013082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082F02AtanDown ^ 2) 5 q11EdgeS005G013082F02AtanP5 q11EdgeS005G013082F02AtanP6 q11EdgeS005G013082F02AtanP5_exact hBridge19
def q11EdgeS005G013082F02AtanSeries : QI := ⟨((627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673 : Rat) / (385 * 2 ^ 403)), ((627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463 : Rat) / (385 * 2 ^ 403))⟩
def q11EdgeS005G013082F02AtanShifted : QI := ⟨((245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401 : Rat) / (36716461181640625 * 2 ^ 403)), ((245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567 : Rat) / (36716461181640625 * 2 ^ 403))⟩
def q11EdgeS005G013082F02AtanPositive : QI := ⟨((945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273 : Rat) / (36716461181640625 * 2 ^ 403)), ((945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479 : Rat) / (36716461181640625 * 2 ^ 403))⟩
def q11EdgeS005G013082F02AtanValue : QI := ⟨((1370992955357 : Rat) / 1099511627776), ((1370992955359 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f54c1926a5598ab2 : q11EdgeS005G013082F02AtanSeries.lo = N3.frac (627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673) (((385 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00685b5601c67e4e : q11EdgeS005G013082F02AtanSeries.hi = N3.frac (627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463) (((385 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanSeries_exact : atser q11EdgeS005G013082F02AtanRatio = q11EdgeS005G013082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082F02AtanRatio q11EdgeS005G013082F02AtanDown q11EdgeS005G013082F02AtanUp q11EdgeS005G013082F02AtanH0 q11EdgeS005G013082F02AtanP6 q11EdgeS005G013082F02AtanSeries
    q11EdgeS005G013082F02AtanDown_exact q11EdgeS005G013082F02AtanUp_exact q11EdgeS005G013082F02AtanH0_exact q11EdgeS005G013082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F02AtanDown = N3.frac (169803699) (2147483648) := by simp only [q11EdgeS005G013082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082F02AtanUp = N3.frac (86939493889) (1099511627776) := by simp only [q11EdgeS005G013082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082F02AtanH0 = N3.frac (801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293) (((385 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_79cf383cf66bc398
  have hBridge7 : q11EdgeS005G013082F02AtanP6 = N3.frac (574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_fb513da23db36f28
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (2147483648 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 2147483648 ≤ (169803699 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G013082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (169803699 : Int) * (801413632917883048511074863446638539608207425406362653957452546186318743458092576898384344204293 : Int) * (((385 * 2 ^ 341 : Nat) : Int) : Int) = (136082999298484704886576954279159113141431631593266956777432430959405265832216171041787608769578163079807 : Int) * 2147483648 * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanH0) = N3.frac (136082999298484704886576954279159113141431631593266956777432430959405265832216171041787608769578163079807) (((385 * 2 ^ 341 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (169803699 : Int) * (574600183127868583742018615502534303824247405482321519005792527627589860356690056322455035025895601 : Int) * (((1 * 2 ^ 403 : Nat) : Int) : Int) = (97569236541189475505286022639189068663747055342051073034482373617724452743459430960071201708571633837628099 : Int) * 2147483648 * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanP6) = N3.frac (97569236541189475505286022639189068663747055342051073034482373617724452743459430960071201708571633837628099) (((1 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (97569236541189475505286022639189068663747055342051073034482373617724452743459430960071201708571633837628099 : Int) * 1 * (((1 * 2 ^ 403 : Nat) : Int) : Int) = (7505325887783805808098924818399159127980542718619313310344797970594188672573802381543938592967048756740623 : Int) * ((1 * 2 ^ 403 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanP6) / (13 : Rat)) = N3.frac (7505325887783805808098924818399159127980542718619313310344797970594188672573802381543938592967048756740623) (((1 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((136082999298484704886576954279159113141431631593266956777432430959405265832216171041787608769578163079807 : Int) * ((1 * 2 ^ 403 : Nat) : Int) - (7505325887783805808098924818399159127980542718619313310344797970594188672573802381543938592967048756740623 : Int) * ((385 * 2 ^ 341 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673 : Int) * ((385 * 2 ^ 341 : Nat) : Int) * ((1 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanH0) - ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanP6) / (13 : Rat))) = N3.frac (627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((136082999298484704886576954279159113141431631593266956777432430959405265832216171041787608769578163079807 : Int) * ((1 * 2 ^ 403 : Nat) : Int) + (7505325887783805808098924818399159127980542718619313310344797970594188672573802381543938592967048756740623 : Int) * ((385 * 2 ^ 341 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (627572065210488839502962861092992151181749039845875880606788693400429513950588054360141035018689795374830082435146243594383 : Int) * ((385 * 2 ^ 341 : Nat) : Int) * ((1 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanH0) + ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanP6) / (13 : Rat))) = N3.frac (627572065210488839502962861092992151181749039845875880606788693400429513950588054360141035018689795374830082435146243594383) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((86939493889 : Int) * 2147483648 - (169803699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := by decide +kernel
  have hBridge43 : (q11EdgeS005G013082F02AtanUp - q11EdgeS005G013082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((627572065210488839502962861092992151181749039845875880606788693400429513950588054360141035018689795374830082435146243594383 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 403 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463 : Int) * ((385 * 2 ^ 403 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanH0) + ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F02AtanUp - q11EdgeS005G013082F02AtanDown)) = N3.frac (627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G013082F02AtanSeries.lo = N3.frac (627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_f54c1926a5598ab2
  have hBridge52 : q11EdgeS005G013082F02AtanSeries.hi = N3.frac (627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_00685b5601c67e4e
  have hInt53 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673 : Int) * ((385 * 2 ^ 403 : Nat) : Int) = (627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673 : Int) * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanH0) - ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanP6) / (13 : Rat))) = q11EdgeS005G013082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463 : Int) * ((385 * 2 ^ 403 : Nat) : Int) = (627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463 : Int) * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanH0) + ((q11EdgeS005G013082F02AtanDown * q11EdgeS005G013082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G013082F02AtanUp - q11EdgeS005G013082F02AtanDown)) = q11EdgeS005G013082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_444caafa66a89028 : q11EdgeS005G013082F02AtanShifted.lo = N3.frac (245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89971a80fca99188 : q11EdgeS005G013082F02AtanShifted.hi = N3.frac (245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanShifted_exact : atanS q11EdgeS005G013082F02AtanReduced = q11EdgeS005G013082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082F02AtanReduced q11EdgeS005G013082F02AtanRatio q11EdgeS005G013082F02AtanIndex q11EdgeS005G013082F02AtanSeries q11EdgeS005G013082F02AtanShifted
    q11EdgeS005G013082F02AtanIndex_exact q11EdgeS005G013082F02AtanRatio_exact q11EdgeS005G013082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082F02AtanSeries.lo = N3.frac (627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_f54c1926a5598ab2
  have hBridge9 : q11EdgeS005G013082F02AtanSeries.hi = N3.frac (627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_00685b5601c67e4e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 403 : Nat) : Int) + (627572065210483060402029267562519915009638872493347335588895356529180548456150696834863153190856006542113497807603553314673 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) = (245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401 : Int) * 1000000000000000000000 * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G013082F02AtanSeries.lo) = N3.frac (245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 403 : Nat) : Int) + (627572065217722350657906267434891751419860197890192982857426318602207970142907258157494029024557988289855170040484603320463 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) = (245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567 : Int) * 1000000000000000000000 * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G013082F02AtanSeries.hi) = N3.frac (245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082F02AtanShifted.lo = N3.frac (245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_444caafa66a89028
  have hBridge21 : q11EdgeS005G013082F02AtanShifted.hi = N3.frac (245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_89971a80fca99188
  have hInt22 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) = (245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G013082F02AtanSeries.lo) = q11EdgeS005G013082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) = (245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G013082F02AtanSeries.hi) = q11EdgeS005G013082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_184805ee2d29d534 : q11EdgeS005G013082F02AtanPositive.lo = N3.frac (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c56f4ca0a2d23856 : q11EdgeS005G013082F02AtanPositive.hi = N3.frac (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS005G013082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082F02AtanPositive_exact : atanP q11EdgeS005G013082F02AtanMagnitude = q11EdgeS005G013082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082F02AtanMagnitude q11EdgeS005G013082F02AtanReduced q11EdgeS005G013082F02AtanShifted q11EdgeS005G013082F02AtanPositive
    q11EdgeS005G013082F02AtanReduced_exact q11EdgeS005G013082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F02AtanMagnitude = N3.frac (700433457956157862181) (235140544831250000000) := by simp only [q11EdgeS005G013082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 235140544831250000000 < (700433457956157862181 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G013082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G013082F02AtanShifted.lo = N3.frac (245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_444caafa66a89028
  have hBridge24 : q11EdgeS005G013082F02AtanShifted.hi = N3.frac (245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_89971a80fca99188
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) - (245663463977517880225870881941323104247735103111682412429733367125848215088438297253180553935309937117325510764923474370006421932525321567 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) = (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F02AtanShifted.hi) = N3.frac (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) - (245663463976827487705749912252775283839629082423016621832351589385669588214869435963305402760256748458929716124469496876011216669449290401 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) = (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F02AtanShifted.lo) = N3.frac (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G013082F02AtanPositive.lo = N3.frac (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_184805ee2d29d534
  have hBridge46 : q11EdgeS005G013082F02AtanPositive.hi = N3.frac (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_c56f4ca0a2d23856
  have hInt47 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) = (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G013082F02AtanShifted.hi) = q11EdgeS005G013082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) = (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G013082F02AtanShifted.lo) = q11EdgeS005G013082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G013082F02AtanValue_exact : atanI q11EdgeS005G013082F02AtanArgument = q11EdgeS005G013082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082F02AtanArgument q11EdgeS005G013082F02AtanMagnitude q11EdgeS005G013082F02AtanPositive q11EdgeS005G013082F02AtanValue
    q11EdgeS005G013082F02AtanMagnitude_exact q11EdgeS005G013082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F02AtanArgument = N3.frac (700433457956157862181) (235140544831250000000) := by simp only [q11EdgeS005G013082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 235140544831250000000 ≤ (700433457956157862181 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082F02AtanPositive.lo = N3.frac (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_184805ee2d29d534
  have hBridge10 : q11EdgeS005G013082F02AtanPositive.hi = N3.frac (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479) (((36716461181640625 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_c56f4ca0a2d23856
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1370992955357 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) ≤ (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 535908247791349518099038647864771525636251358592722463768505268767826751108768873944663677161381275311136264681708073498609380196874190848 rfl
  have hInt13 : (945767673104171545036331002493422520742500853197008021560797331982332988118416144553052032024979178708337526140131745880655548107368858273 : Int) * 1099511627776 < ((1370992955357 : Int)+1) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 222580371489244206737332874062993040111533622363737384589499379263903392992552430325060948245153350774391324131698134501390619803125809151 rfl
  have hBridge14 : (rdn q11EdgeS005G013082F02AtanPositive.lo) = N3.frac (1370992955357) 1099511627776 := root129_rdn_cert (1370992955357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1370992955359 : Int)-1) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) < (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 536514236283173290123318610883419849090756786880660697624357097750812091048537852163803796576789932404231792277669020702502056821159624703 rfl
  have hInt17 : (945767673104861937560244415278373309774788731495312634986918034627293914233775029083085833920538973888081943907618396505078391314511920479 : Int) * 1099511627776 ≤ (1370992955359 : Int) * ((36716461181640625 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 221974382997420434713052911044344716657028194075799150733647550280918053052783452105920828829744693681295796535737187297497943178840375296 rfl
  have hBridge18 : (rup q11EdgeS005G013082F02AtanPositive.hi) = N3.frac (1370992955359) 1099511627776 := root129_rup_cert (1370992955359 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082F02AtanValue.lo = N3.frac (1370992955357) (1099511627776) := by simp only [q11EdgeS005G013082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082F02AtanValue.hi = N3.frac (1370992955359) (1099511627776) := by simp only [q11EdgeS005G013082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1370992955357 : Int) * 1099511627776 = (1370992955357 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082F02AtanPositive.lo) = q11EdgeS005G013082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1370992955359 : Int) * 1099511627776 = (1370992955359 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082F02AtanPositive.hi) = q11EdgeS005G013082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082F02 : EV := ⟨⟨((598176141279 : Rat) / 274877906944), ((2392704565193 : Rat) / 1099511627776)⟩, ⟨((683576680537 : Rat) / 549755813888), ((2734306722193 : Rat) / 2199023255552)⟩, ⟨((1370992955357 : Rat) / 1099511627776), ((1370992955359 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082F02AtU_exact : edge q11EdgeS005G013082F02U q11EdgeS005G013082Y = q11EdgeS005G013082F02 := by
  refine q11Edge082_exact q11EdgeS005G013082F02U q11EdgeS005G013082Y q11EdgeS005G013082F02LogArgument q11EdgeS005G013082F02AtanArgument q11EdgeS005G013082F02LogValue q11EdgeS005G013082F02AtanValue q11EdgeS005G013082F02
    q11EdgeS005G013082F02LogArgument_exact q11EdgeS005G013082F02AtanArgument_exact q11EdgeS005G013082F02LogValue_exact q11EdgeS005G013082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082F02U = N3.frac (700433457956157862181) (213081574157867845000) := by simp only [q11EdgeS005G013082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (213081574157867845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (700433457956157862181 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082F02LogValue.lo = N3.frac (683576680537) (274877906944) := by simp only [q11EdgeS005G013082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082F02LogValue.hi = N3.frac (2734306722193) (1099511627776) := by simp only [q11EdgeS005G013082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (683576680537 : Int) * (549755813888 : Int) = (683576680537 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.lo) = N3.frac (683576680537) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2734306722193 : Int) * (2199023255552 : Int) = (2734306722193 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.hi) = N3.frac (2734306722193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082F02AtanValue.lo = N3.frac (1370992955357) (1099511627776) := by simp only [q11EdgeS005G013082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082F02AtanValue.hi = N3.frac (1370992955359) (1099511627776) := by simp only [q11EdgeS005G013082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((683576680537 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (133820866649 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.lo) - (1 : Rat)) = N3.frac (133820866649) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (700433457956157862181 : Int) * (133820866649 : Int) * (117142834225694865326719631360000 : Int) = (93732612373648949363316521301469 : Int) * 213081574157867845000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.lo) - (1 : Rat))) = N3.frac (93732612373648949363316521301469) (117142834225694865326719631360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (1370992955357 : Int) * (2928570855642371633167990784 : Int) = (4029700381030632354356328125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082F02AtanValue.lo) = N3.frac (4029700381030632354356328125) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (117142834225694865326719631360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((93732612373648949363316521301469 : Int) * 2928570855642371633167990784 + (4029700381030632354356328125 : Int) * 117142834225694865326719631360000) * (117142834225694865326719631360000 : Int) = (254920627614874243537569646301469 : Int) * 117142834225694865326719631360000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F02AtanValue.lo)) = N3.frac (254920627614874243537569646301469) (117142834225694865326719631360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2734306722193 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (535283466641 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.hi) - (1 : Rat)) = N3.frac (535283466641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (700433457956157862181 : Int) * (535283466641 : Int) * (468571336902779461306878525440000 : Int) = (374930449526115303061293189004021 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.hi) - (1 : Rat))) = N3.frac (374930449526115303061293189004021) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (1370992955359 : Int) * (2928570855642371633167990784 : Int) = (4029700381036510867977109375 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082F02AtanValue.hi) = N3.frac (4029700381036510867977109375) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (468571336902779461306878525440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((374930449526115303061293189004021 : Int) * 2928570855642371633167990784 + (4029700381036510867977109375 : Int) * 468571336902779461306878525440000) * (468571336902779461306878525440000 : Int) = (1019682510491957041937630689004021 : Int) * 468571336902779461306878525440000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F02AtanValue.hi)) = N3.frac (1019682510491957041937630689004021) (468571336902779461306878525440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117142834225694865326719631360000 : Nat) := by decide +kernel
  have hInt79 : (2392704565116 : Int) * 117142834225694865326719631360000 ≤ (254920627614874243537569646301469 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (254920627614874243537569646301469 : Int) * 1099511627776 < ((2392704565116 : Int)+1) * 117142834225694865326719631360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F02AtanValue.lo))) = N3.frac (2392704565116) 1099511627776 := root129_rdn_cert (2392704565116 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (468571336902779461306878525440000 : Nat) := by decide +kernel
  have hInt83 : ((2392704565193 : Int)-1) * 468571336902779461306878525440000 < (1019682510491957041937630689004021 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1019682510491957041937630689004021 : Int) * 1099511627776 ≤ (2392704565193 : Int) * 468571336902779461306878525440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F02AtanValue.hi))) = N3.frac (2392704565193) 1099511627776 := root129_rup_cert (2392704565193 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082F02.g.lo = N3.frac (598176141279) (274877906944) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2392704565116 : Int) * 274877906944 = (598176141279 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F02AtanValue.lo))) = q11EdgeS005G013082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082F02.g.hi = N3.frac (2392704565193) (1099511627776) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2392704565193 : Int) * 1099511627776 = (2392704565193 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082F02AtanValue.hi))) = q11EdgeS005G013082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082F02.l.lo = N3.frac (683576680537) (549755813888) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (683576680537 : Int) * 549755813888 = (683576680537 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.lo) = q11EdgeS005G013082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082F02.l.hi = N3.frac (2734306722193) (2199023255552) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2734306722193 : Int) * 2199023255552 = (2734306722193 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082F02LogValue.hi) = q11EdgeS005G013082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082F02.a.lo = N3.frac (1370992955357) (1099511627776) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1370992955357 : Int) * 1099511627776 = (1370992955357 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082F02AtanValue.lo = q11EdgeS005G013082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082F02.a.hi = N3.frac (1370992955359) (1099511627776) := by simp only [q11EdgeS005G013082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1370992955359 : Int) * 1099511627776 = (1370992955359 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082F02AtanValue.hi = q11EdgeS005G013082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082F02_exact : edge (q11EdgeS005G013082X + frequencyEdge 2) q11EdgeS005G013082Y = q11EdgeS005G013082F02 := by
  rw [q11EdgeS005G013082F02U_exact]
  exact q11EdgeS005G013082F02AtU_exact

end Li2Lean.P0.Q11Data
end
