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

def q11EdgeS005G013082E0U : Rat := ((167729522561488249681 : Rat) / 213081574157867845000)
def q11EdgeS005G013082E0LogArgument : Rat := ((83424268562241886861467181993832996601761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082E0AtanArgument : Rat := ((167729522561488249681 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082E0U_exact : q11EdgeS005G013082X = q11EdgeS005G013082E0U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E0U = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167729522561488249681 : Int) * 213081574157867845000 = (167729522561488249681 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082X = q11EdgeS005G013082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G013082E0LogArgument_exact : q11EdgeS005G013082E0U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082E0LogArgument := by
  have hBridge1 : q11EdgeS005G013082E0U = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (167729522561488249681 : Int) * (167729522561488249681 : Int) * (45403757245594933818098316484944025000000 : Int) = (28133192738704795770490619493832996601761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E0U * q11EdgeS005G013082E0U) = N3.frac (28133192738704795770490619493832996601761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0U ^ 2) = (q11EdgeS005G013082E0U * q11EdgeS005G013082E0U) := pow_two q11EdgeS005G013082E0U
  have hBridge8 : (q11EdgeS005G013082E0U ^ 2) = N3.frac (28133192738704795770490619493832996601761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28133192738704795770490619493832996601761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (83424268562241886861467181993832996601761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082E0U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (83424268562241886861467181993832996601761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082E0LogArgument = N3.frac (83424268562241886861467181993832996601761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (83424268562241886861467181993832996601761 : Int) * 45403757245594933818098316484944025000000 = (83424268562241886861467181993832996601761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082E0U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082E0AtanArgument_exact : q11EdgeS005G013082E0U / q11EdgeS005G013082Y = q11EdgeS005G013082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G013082E0U = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (167729522561488249681 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (167729522561488249681 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E0U / q11EdgeS005G013082Y) = N3.frac (167729522561488249681) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082E0AtanArgument = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (167729522561488249681 : Int) * 235140544831250000000 = (167729522561488249681 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082E0U / q11EdgeS005G013082Y) = q11EdgeS005G013082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082E0LogK : Int := 1
def q11EdgeS005G013082E0LogDown : Rat := ((505057064037 : Rat) / 549755813888)
def q11EdgeS005G013082E0LogUp : Rat := ((1010114128075 : Rat) / 1099511627776)
def q11EdgeS005G013082E0LogY : Rat := ((-44698749851 : Rat) / 1054812877925)
theorem q11EdgeS005G013082E0LogK_exact : logRed q11EdgeS005G013082E0LogArgument = q11EdgeS005G013082E0LogK := by
  have hBridge1 : q11EdgeS005G013082E0LogArgument = N3.frac (83424268562241886861467181993832996601761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-13256712308508079971605964772110014120159 : Int) * 83424268562241886861467181993832996601761 + (24357709470941482665312646401052682109653 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082E0LogArgument.num = (83424268562241886861467181993832996601761 : Int) ∧ q11EdgeS005G013082E0LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (-13256712308508079971605964772110014120159) (24357709470941482665312646401052682109653) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 83424268562241886861467181993832996601761 := by decide +kernel
  have hInt6 : (83424268562241886861467181993832996601761 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 83424268562241886861467181993832996601761 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (83424268562241886861467181993832996601761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (83424268562241886861467181993832996601761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082E0LogArgument / pow2z (0 : Int)) = N3.frac (83424268562241886861467181993832996601761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 45403757245594933818098316484944025000000 < (83424268562241886861467181993832996601761 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082E0LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082E0LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 83424268562241886861467181993832996601761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082E0LogArgument (0) he hBridge42
theorem q11EdgeS005G013082E0LogDown_exact : rdn (q11EdgeS005G013082E0LogArgument / pow2z q11EdgeS005G013082E0LogK) = q11EdgeS005G013082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G013082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogArgument = N3.frac (83424268562241886861467181993832996601761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90807514491189867636196632969888050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83424268562241886861467181993832996601761 : Int) * 1 * (90807514491189867636196632969888050000000 : Int) = (83424268562241886861467181993832996601761 : Int) * 45403757245594933818098316484944025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E0LogArgument / pow2z q11EdgeS005G013082E0LogK) = N3.frac (83424268562241886861467181993832996601761) (90807514491189867636196632969888050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90807514491189867636196632969888050000000 : Nat) := by decide +kernel
  have hInt17 : (1010114128074 : Int) * 90807514491189867636196632969888050000000 ≤ (83424268562241886861467181993832996601761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (83424268562241886861467181993832996601761 : Int) * 1099511627776 < ((1010114128074 : Int)+1) * 90807514491189867636196632969888050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082E0LogArgument / pow2z q11EdgeS005G013082E0LogK)) = N3.frac (1010114128074) 1099511627776 := root129_rdn_cert (1010114128074 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082E0LogDown = N3.frac (505057064037) (549755813888) := by simp only [q11EdgeS005G013082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1010114128074 : Int) * 549755813888 = (505057064037 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082E0LogArgument / pow2z q11EdgeS005G013082E0LogK)) = q11EdgeS005G013082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082E0LogUp_exact : rup (q11EdgeS005G013082E0LogArgument / pow2z q11EdgeS005G013082E0LogK) = q11EdgeS005G013082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G013082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogArgument = N3.frac (83424268562241886861467181993832996601761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90807514491189867636196632969888050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83424268562241886861467181993832996601761 : Int) * 1 * (90807514491189867636196632969888050000000 : Int) = (83424268562241886861467181993832996601761 : Int) * 45403757245594933818098316484944025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E0LogArgument / pow2z q11EdgeS005G013082E0LogK) = N3.frac (83424268562241886861467181993832996601761) (90807514491189867636196632969888050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90807514491189867636196632969888050000000 : Nat) := by decide +kernel
  have hInt17 : ((1010114128075 : Int)-1) * 90807514491189867636196632969888050000000 < (83424268562241886861467181993832996601761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (83424268562241886861467181993832996601761 : Int) * 1099511627776 ≤ (1010114128075 : Int) * 90807514491189867636196632969888050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082E0LogArgument / pow2z q11EdgeS005G013082E0LogK)) = N3.frac (1010114128075) 1099511627776 := root129_rup_cert (1010114128075 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082E0LogUp = N3.frac (1010114128075) (1099511627776) := by simp only [q11EdgeS005G013082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1010114128075 : Int) * 1099511627776 = (1010114128075 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082E0LogArgument / pow2z q11EdgeS005G013082E0LogK)) = q11EdgeS005G013082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082E0LogY_exact : logCoordinate q11EdgeS005G013082E0LogDown = q11EdgeS005G013082E0LogY := by
  have hBridge1 : q11EdgeS005G013082E0LogDown = N3.frac (505057064037) (549755813888) := by simp only [q11EdgeS005G013082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((505057064037 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-44698749851 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082E0LogDown - (1 : Rat)) = N3.frac (-44698749851) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((505057064037 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1054812877925 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082E0LogDown + (1 : Rat)) = N3.frac (1054812877925) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-44698749851 : Int) * 549755813888 * (1054812877925 : Int) = (-44698749851 : Int) * 549755813888 * (1054812877925 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082E0LogDown - (1 : Rat)) / (q11EdgeS005G013082E0LogDown + (1 : Rat))) = N3.frac (-44698749851) (1054812877925) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082E0LogDown = ((q11EdgeS005G013082E0LogDown - (1 : Rat)) / (q11EdgeS005G013082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082E0LogDown = N3.frac (-44698749851) (1054812877925) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-44698749851 : Int) * 1054812877925 = (-44698749851 : Int) * 1054812877925 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082E0LogDown = q11EdgeS005G013082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082E0LogH0 : Rat := ((168907754500436579049506100866495689237662260952457464364167341423612268220149959165004170477148018853730747061603255210884 : Rat) / 168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875)
def q11EdgeS005G013082E0LogH1 : Rat := ((50627397051814181777222353597705571176202939759315617207831151021109914540254884427874993583474209 : Rat) / 151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875)
def q11EdgeS005G013082E0LogH2 : Rat := ((27307076316540417645679722027956159095667327838851513019112194535181578784 : Rat) / 136360232994501718096100356773914564038420733924390281972052452424560546875)
def q11EdgeS005G013082E0LogH3 : Rat := ((122728075204783359053191968868238599035592769547263 : Rat) / 857896563100509090910072344620588337425360801953125)
def q11EdgeS005G013082E0LogH4 : Rat := ((12256914085944810928061684 : Rat) / 110150390536205674278256875)
def q11EdgeS005G013082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082E0LogP1 : Rat := ((1997978238242272522201 : Rat) / 1112630207436420952305625)
def q11EdgeS005G013082E0LogP2 : Rat := ((3991917040489695098104635698689634037884401 : Rat) / 1237945978500013118196352589640098611003406640625)
def q11EdgeS005G013082E0LogP3 : Rat := ((7975763375766907479084927044467090149208902266717351816344086601 : Rat) / 1377376090853552708041417745191056202408290241660507898707600529541015625)
def q11EdgeS005G013082E0LogP4 : Rat := ((15935401658152006013296535186290620355848678057158222803045376590102539433695839128801 : Rat) / 1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625)
def q11EdgeS005G013082E0LogP5 : Rat := ((31838585730637533262618100032499005736622446770270660658039389634560035427397153652309830185451764771011001 : Rat) / 1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625)
def q11EdgeS005G013082E0LogP6 : Rat := ((63612801426224735792986426353091625821916862458150453458550799617707508782819977440408682575881571779710435884295630420987733201 : Rat) / 1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625)
theorem q11EdgeS005G013082E0LogH6_exact : hsum (q11EdgeS005G013082E0LogY ^ 2) 6 0 = q11EdgeS005G013082E0LogH6 := by
  have hBridge1 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge8 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082E0LogH5_exact : hsum (q11EdgeS005G013082E0LogY ^ 2) 5 1 = q11EdgeS005G013082E0LogH5 := by
  have hBridge1 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge8 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1997978238242272522201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1112630207436420952305625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH6)) = q11EdgeS005G013082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 5 0 q11EdgeS005G013082E0LogH6 q11EdgeS005G013082E0LogH5 q11EdgeS005G013082E0LogH6_exact hBridge32
theorem q11EdgeS005G013082E0LogH4_exact : hsum (q11EdgeS005G013082E0LogY ^ 2) 4 2 = q11EdgeS005G013082E0LogH4 := by
  have hBridge1 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge8 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogH4 = N3.frac (12256914085944810928061684) (110150390536205674278256875) := by simp only [q11EdgeS005G013082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12238932281800630475361875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1997978238242272522201 : Int) * (1 : Int) * (12238932281800630475361875 : Int) = (1997978238242272522201 : Int) * 1112630207436420952305625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH5) = N3.frac (1997978238242272522201) (12238932281800630475361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12238932281800630475361875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (110150390536205674278256875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12238932281800630475361875 + (1997978238242272522201 : Int) * 9) * (110150390536205674278256875 : Int) = (12256914085944810928061684 : Int) * 9 * 12238932281800630475361875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH5)) = N3.frac (12256914085944810928061684) (110150390536205674278256875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110150390536205674278256875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (110150390536205674278256875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12256914085944810928061684 : Int) * 110150390536205674278256875 = (12256914085944810928061684 : Int) * 110150390536205674278256875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH5)) = q11EdgeS005G013082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 4 1 q11EdgeS005G013082E0LogH5 q11EdgeS005G013082E0LogH4 q11EdgeS005G013082E0LogH5_exact hBridge32
theorem q11EdgeS005G013082E0LogH3_exact : hsum (q11EdgeS005G013082E0LogY ^ 2) 3 3 = q11EdgeS005G013082E0LogH3 := by
  have hBridge1 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge8 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogH3 = N3.frac (122728075204783359053191968868238599035592769547263) (857896563100509090910072344620588337425360801953125) := by simp only [q11EdgeS005G013082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E0LogH4 = N3.frac (12256914085944810928061684) (110150390536205674278256875) := by simp only [q11EdgeS005G013082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (110150390536205674278256875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (122556651871501298701438906374369762489337257421875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1997978238242272522201 : Int) * (12256914085944810928061684 : Int) * (122556651871501298701438906374369762489337257421875 : Int) = (24489047611722907393294641981262363750787446484 : Int) * 1112630207436420952305625 * 110150390536205674278256875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH4) = N3.frac (24489047611722907393294641981262363750787446484) (122556651871501298701438906374369762489337257421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (122556651871501298701438906374369762489337257421875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (857896563100509090910072344620588337425360801953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 122556651871501298701438906374369762489337257421875 + (24489047611722907393294641981262363750787446484 : Int) * 7) * (857896563100509090910072344620588337425360801953125 : Int) = (122728075204783359053191968868238599035592769547263 : Int) * 7 * 122556651871501298701438906374369762489337257421875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH4)) = N3.frac (122728075204783359053191968868238599035592769547263) (857896563100509090910072344620588337425360801953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (857896563100509090910072344620588337425360801953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (857896563100509090910072344620588337425360801953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (122728075204783359053191968868238599035592769547263 : Int) * 857896563100509090910072344620588337425360801953125 = (122728075204783359053191968868238599035592769547263 : Int) * 857896563100509090910072344620588337425360801953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH4)) = q11EdgeS005G013082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 3 2 q11EdgeS005G013082E0LogH4 q11EdgeS005G013082E0LogH3 q11EdgeS005G013082E0LogH4_exact hBridge32
theorem q11EdgeS005G013082E0LogH2_exact : hsum (q11EdgeS005G013082E0LogY ^ 2) 2 4 = q11EdgeS005G013082E0LogH2 := by
  have hBridge1 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge8 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogH2 = N3.frac (27307076316540417645679722027956159095667327838851513019112194535181578784) (136360232994501718096100356773914564038420733924390281972052452424560546875) := by simp only [q11EdgeS005G013082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E0LogH3 = N3.frac (122728075204783359053191968868238599035592769547263) (857896563100509090910072344620588337425360801953125) := by simp only [q11EdgeS005G013082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (857896563100509090910072344620588337425360801953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (136360232994501718096100356773914564038420733924390281972052452424560546875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1997978238242272522201 : Int) * (122728075204783359053191968868238599035592769547263 : Int) * (136360232994501718096100356773914564038420733924390281972052452424560546875 : Int) = (35029717640074026459650673173246287983181053973456624701704050269469409 : Int) * 1112630207436420952305625 * 857896563100509090910072344620588337425360801953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH3) = N3.frac (35029717640074026459650673173246287983181053973456624701704050269469409) (136360232994501718096100356773914564038420733924390281972052452424560546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136360232994501718096100356773914564038420733924390281972052452424560546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (136360232994501718096100356773914564038420733924390281972052452424560546875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 136360232994501718096100356773914564038420733924390281972052452424560546875 + (35029717640074026459650673173246287983181053973456624701704050269469409 : Int) * 5) * (136360232994501718096100356773914564038420733924390281972052452424560546875 : Int) = (27307076316540417645679722027956159095667327838851513019112194535181578784 : Int) * 5 * 136360232994501718096100356773914564038420733924390281972052452424560546875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH3)) = N3.frac (27307076316540417645679722027956159095667327838851513019112194535181578784) (136360232994501718096100356773914564038420733924390281972052452424560546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136360232994501718096100356773914564038420733924390281972052452424560546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (136360232994501718096100356773914564038420733924390281972052452424560546875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27307076316540417645679722027956159095667327838851513019112194535181578784 : Int) * 136360232994501718096100356773914564038420733924390281972052452424560546875 = (27307076316540417645679722027956159095667327838851513019112194535181578784 : Int) * 136360232994501718096100356773914564038420733924390281972052452424560546875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH3)) = q11EdgeS005G013082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 2 3 q11EdgeS005G013082E0LogH3 q11EdgeS005G013082E0LogH2 q11EdgeS005G013082E0LogH3_exact hBridge32
theorem q11EdgeS005G013082E0LogH1_exact : hsum (q11EdgeS005G013082E0LogY ^ 2) 1 5 = q11EdgeS005G013082E0LogH1 := by
  have hBridge1 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge8 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogH1 = N3.frac (50627397051814181777222353597705571176202939759315617207831151021109914540254884427874993583474209) (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875) := by simp only [q11EdgeS005G013082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E0LogH2 = N3.frac (27307076316540417645679722027956159095667327838851513019112194535181578784) (136360232994501718096100356773914564038420733924390281972052452424560546875) := by simp only [q11EdgeS005G013082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (136360232994501718096100356773914564038420733924390281972052452424560546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1997978238242272522201 : Int) * (27307076316540417645679722027956159095667327838851513019112194535181578784 : Int) * (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 : Int) = (54558944230468708156642718967322386097962598406796644692308341299980619476749112513512870583584 : Int) * 1112630207436420952305625 * 136360232994501718096100356773914564038420733924390281972052452424560546875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH2) = N3.frac (54558944230468708156642718967322386097962598406796644692308341299980619476749112513512870583584) (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 + (54558944230468708156642718967322386097962598406796644692308341299980619476749112513512870583584 : Int) * 3) * (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 : Int) = (50627397051814181777222353597705571176202939759315617207831151021109914540254884427874993583474209 : Int) * 3 * 151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH2)) = N3.frac (50627397051814181777222353597705571176202939759315617207831151021109914540254884427874993583474209) (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50627397051814181777222353597705571176202939759315617207831151021109914540254884427874993583474209 : Int) * 151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 = (50627397051814181777222353597705571176202939759315617207831151021109914540254884427874993583474209 : Int) * 151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH2)) = q11EdgeS005G013082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 1 4 q11EdgeS005G013082E0LogH2 q11EdgeS005G013082E0LogH1 q11EdgeS005G013082E0LogH2_exact hBridge32
theorem q11EdgeS005G013082E0LogH0_exact : hsum (q11EdgeS005G013082E0LogY ^ 2) 0 6 = q11EdgeS005G013082E0LogH0 := by
  have hBridge1 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge8 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082E0LogH0 = N3.frac (168907754500436579049506100866495689237662260952457464364167341423612268220149959165004170477148018853730747061603255210884) (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875) := by simp only [q11EdgeS005G013082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082E0LogH1 = N3.frac (50627397051814181777222353597705571176202939759315617207831151021109914540254884427874993583474209) (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875) := by simp only [q11EdgeS005G013082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1997978238242272522201 : Int) * (50627397051814181777222353597705571176202939759315617207831151021109914540254884427874993583474209 : Int) * (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 : Int) = (101152437568375720786880919877305490239527132326185573360505221385219378024290269650214431959922139582468729846663414009 : Int) * 1112630207436420952305625 * 151718514322751139207197132636214746370314931482726461689416528039429801762334405946084442138671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH1) = N3.frac (101152437568375720786880919877305490239527132326185573360505221385219378024290269650214431959922139582468729846663414009) (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 + (101152437568375720786880919877305490239527132326185573360505221385219378024290269650214431959922139582468729846663414009 : Int) * 1) * (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 : Int) = (168907754500436579049506100866495689237662260952457464364167341423612268220149959165004170477148018853730747061603255210884 : Int) * 1 * 168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH1)) = N3.frac (168907754500436579049506100866495689237662260952457464364167341423612268220149959165004170477148018853730747061603255210884) (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (168907754500436579049506100866495689237662260952457464364167341423612268220149959165004170477148018853730747061603255210884 : Int) * 168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 = (168907754500436579049506100866495689237662260952457464364167341423612268220149959165004170477148018853730747061603255210884 : Int) * 168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082E0LogY ^ 2) * q11EdgeS005G013082E0LogH1)) = q11EdgeS005G013082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 0 5 q11EdgeS005G013082E0LogH1 q11EdgeS005G013082E0LogH0 q11EdgeS005G013082E0LogH1_exact hBridge32
theorem q11EdgeS005G013082E0LogP0_exact : (q11EdgeS005G013082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082E0LogP0 := by
  have hBridge1 : q11EdgeS005G013082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082E0LogP1_exact : (q11EdgeS005G013082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082E0LogP1 := by
  have hBridge1 : q11EdgeS005G013082E0LogP1 = N3.frac (1997978238242272522201) (1112630207436420952305625) := by simp only [q11EdgeS005G013082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge10 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1997978238242272522201 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1 * 1112630207436420952305625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E0LogP0 * (q11EdgeS005G013082E0LogY ^ 2)) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1997978238242272522201 : Int) * 1112630207436420952305625 = (1997978238242272522201 : Int) * 1112630207436420952305625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E0LogP0 * (q11EdgeS005G013082E0LogY ^ 2)) = q11EdgeS005G013082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 0 q11EdgeS005G013082E0LogP0 q11EdgeS005G013082E0LogP1 q11EdgeS005G013082E0LogP0_exact hBridge19
theorem q11EdgeS005G013082E0LogP2_exact : (q11EdgeS005G013082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082E0LogP2 := by
  have hBridge1 : q11EdgeS005G013082E0LogP2 = N3.frac (3991917040489695098104635698689634037884401) (1237945978500013118196352589640098611003406640625) := by simp only [q11EdgeS005G013082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E0LogP1 = N3.frac (1997978238242272522201) (1112630207436420952305625) := by simp only [q11EdgeS005G013082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge10 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge9.trans hBridge8
  have hInt11 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1237945978500013118196352589640098611003406640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1997978238242272522201 : Int) * (1997978238242272522201 : Int) * (1237945978500013118196352589640098611003406640625 : Int) = (3991917040489695098104635698689634037884401 : Int) * 1112630207436420952305625 * 1112630207436420952305625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E0LogP1 * (q11EdgeS005G013082E0LogY ^ 2)) = N3.frac (3991917040489695098104635698689634037884401) (1237945978500013118196352589640098611003406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1237945978500013118196352589640098611003406640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1237945978500013118196352589640098611003406640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3991917040489695098104635698689634037884401 : Int) * 1237945978500013118196352589640098611003406640625 = (3991917040489695098104635698689634037884401 : Int) * 1237945978500013118196352589640098611003406640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E0LogP1 * (q11EdgeS005G013082E0LogY ^ 2)) = q11EdgeS005G013082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 1 q11EdgeS005G013082E0LogP1 q11EdgeS005G013082E0LogP2 q11EdgeS005G013082E0LogP1_exact hBridge19
theorem q11EdgeS005G013082E0LogP3_exact : (q11EdgeS005G013082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082E0LogP3 := by
  have hBridge1 : q11EdgeS005G013082E0LogP3 = N3.frac (7975763375766907479084927044467090149208902266717351816344086601) (1377376090853552708041417745191056202408290241660507898707600529541015625) := by simp only [q11EdgeS005G013082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E0LogP2 = N3.frac (3991917040489695098104635698689634037884401) (1237945978500013118196352589640098611003406640625) := by simp only [q11EdgeS005G013082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge10 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge9.trans hBridge8
  have hInt11 : (1237945978500013118196352589640098611003406640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1377376090853552708041417745191056202408290241660507898707600529541015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3991917040489695098104635698689634037884401 : Int) * (1997978238242272522201 : Int) * (1377376090853552708041417745191056202408290241660507898707600529541015625 : Int) = (7975763375766907479084927044467090149208902266717351816344086601 : Int) * 1237945978500013118196352589640098611003406640625 * 1112630207436420952305625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E0LogP2 * (q11EdgeS005G013082E0LogY ^ 2)) = N3.frac (7975763375766907479084927044467090149208902266717351816344086601) (1377376090853552708041417745191056202408290241660507898707600529541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1377376090853552708041417745191056202408290241660507898707600529541015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1377376090853552708041417745191056202408290241660507898707600529541015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7975763375766907479084927044467090149208902266717351816344086601 : Int) * 1377376090853552708041417745191056202408290241660507898707600529541015625 = (7975763375766907479084927044467090149208902266717351816344086601 : Int) * 1377376090853552708041417745191056202408290241660507898707600529541015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E0LogP2 * (q11EdgeS005G013082E0LogY ^ 2)) = q11EdgeS005G013082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 2 q11EdgeS005G013082E0LogP2 q11EdgeS005G013082E0LogP3 q11EdgeS005G013082E0LogP2_exact hBridge19
theorem q11EdgeS005G013082E0LogP4_exact : (q11EdgeS005G013082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082E0LogP4 := by
  have hBridge1 : q11EdgeS005G013082E0LogP4 = N3.frac (15935401658152006013296535186290620355848678057158222803045376590102539433695839128801) (1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625) := by simp only [q11EdgeS005G013082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E0LogP3 = N3.frac (7975763375766907479084927044467090149208902266717351816344086601) (1377376090853552708041417745191056202408290241660507898707600529541015625) := by simp only [q11EdgeS005G013082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge10 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge9.trans hBridge8
  have hInt11 : (1377376090853552708041417745191056202408290241660507898707600529541015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7975763375766907479084927044467090149208902266717351816344086601 : Int) * (1997978238242272522201 : Int) * (1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625 : Int) = (15935401658152006013296535186290620355848678057158222803045376590102539433695839128801 : Int) * 1377376090853552708041417745191056202408290241660507898707600529541015625 * 1112630207436420952305625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E0LogP3 * (q11EdgeS005G013082E0LogY ^ 2)) = N3.frac (15935401658152006013296535186290620355848678057158222803045376590102539433695839128801) (1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15935401658152006013296535186290620355848678057158222803045376590102539433695839128801 : Int) * 1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625 = (15935401658152006013296535186290620355848678057158222803045376590102539433695839128801 : Int) * 1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E0LogP3 * (q11EdgeS005G013082E0LogY ^ 2)) = q11EdgeS005G013082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 3 q11EdgeS005G013082E0LogP3 q11EdgeS005G013082E0LogP4 q11EdgeS005G013082E0LogP3_exact hBridge19
theorem q11EdgeS005G013082E0LogP5_exact : (q11EdgeS005G013082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082E0LogP5 := by
  have hBridge1 : q11EdgeS005G013082E0LogP5 = N3.frac (31838585730637533262618100032499005736622446770270660658039389634560035427397153652309830185451764771011001) (1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625) := by simp only [q11EdgeS005G013082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E0LogP4 = N3.frac (15935401658152006013296535186290620355848678057158222803045376590102539433695839128801) (1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625) := by simp only [q11EdgeS005G013082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge10 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge9.trans hBridge8
  have hInt11 : (1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15935401658152006013296535186290620355848678057158222803045376590102539433695839128801 : Int) * (1997978238242272522201 : Int) * (1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625 : Int) = (31838585730637533262618100032499005736622446770270660658039389634560035427397153652309830185451764771011001 : Int) * 1532510245684354941486839723598128751215302338209358198882995232721513149114488948950347900390625 * 1112630207436420952305625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E0LogP4 * (q11EdgeS005G013082E0LogY ^ 2)) = N3.frac (31838585730637533262618100032499005736622446770270660658039389634560035427397153652309830185451764771011001) (1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31838585730637533262618100032499005736622446770270660658039389634560035427397153652309830185451764771011001 : Int) * 1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625 = (31838585730637533262618100032499005736622446770270660658039389634560035427397153652309830185451764771011001 : Int) * 1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E0LogP4 * (q11EdgeS005G013082E0LogY ^ 2)) = q11EdgeS005G013082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 4 q11EdgeS005G013082E0LogP4 q11EdgeS005G013082E0LogP5 q11EdgeS005G013082E0LogP4_exact hBridge19
theorem q11EdgeS005G013082E0LogP6_exact : (q11EdgeS005G013082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082E0LogP6 := by
  have hBridge1 : q11EdgeS005G013082E0LogP6 = N3.frac (63612801426224735792986426353091625821916862458150453458550799617707508782819977440408682575881571779710435884295630420987733201) (1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625) := by simp only [q11EdgeS005G013082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082E0LogP5 = N3.frac (31838585730637533262618100032499005736622446770270660658039389634560035427397153652309830185451764771011001) (1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625) := by simp only [q11EdgeS005G013082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge10 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge9.trans hBridge8
  have hInt11 : (1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31838585730637533262618100032499005736622446770270660658039389634560035427397153652309830185451764771011001 : Int) * (1997978238242272522201 : Int) * (1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625 : Int) = (63612801426224735792986426353091625821916862458150453458550799617707508782819977440408682575881571779710435884295630420987733201 : Int) * 1705117192554224276047668888349680643913360947678093725159665012143707564061875443387413697426142391052002811431884765625 * 1112630207436420952305625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082E0LogP5 * (q11EdgeS005G013082E0LogY ^ 2)) = N3.frac (63612801426224735792986426353091625821916862458150453458550799617707508782819977440408682575881571779710435884295630420987733201) (1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63612801426224735792986426353091625821916862458150453458550799617707508782819977440408682575881571779710435884295630420987733201 : Int) * 1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625 = (63612801426224735792986426353091625821916862458150453458550799617707508782819977440408682575881571779710435884295630420987733201 : Int) * 1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082E0LogP5 * (q11EdgeS005G013082E0LogY ^ 2)) = q11EdgeS005G013082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0LogY ^ 2) 5 q11EdgeS005G013082E0LogP5 q11EdgeS005G013082E0LogP6 q11EdgeS005G013082E0LogP5_exact hBridge19
def q11EdgeS005G013082E0LogPositive : QI := ⟨((167220434453 : Rat) / 274877906944), ((334440868907 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082E0LogPositive_exact : logPos q11EdgeS005G013082E0LogArgument q11EdgeS005G013082E0LogK = q11EdgeS005G013082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082E0LogArgument q11EdgeS005G013082E0LogK q11EdgeS005G013082E0LogDown q11EdgeS005G013082E0LogUp q11EdgeS005G013082E0LogY q11EdgeS005G013082E0LogH0 q11EdgeS005G013082E0LogP6 q11EdgeS005G013082E0LogPositive
    q11EdgeS005G013082E0LogDown_exact q11EdgeS005G013082E0LogUp_exact q11EdgeS005G013082E0LogY_exact q11EdgeS005G013082E0LogH0_exact q11EdgeS005G013082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E0LogDown = N3.frac (505057064037) (549755813888) := by simp only [q11EdgeS005G013082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082E0LogUp = N3.frac (1010114128075) (1099511627776) := by simp only [q11EdgeS005G013082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082E0LogY = N3.frac (-44698749851) (1054812877925) := by simp only [q11EdgeS005G013082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082E0LogH0 = N3.frac (168907754500436579049506100866495689237662260952457464364167341423612268220149959165004170477148018853730747061603255210884) (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875) := by simp only [q11EdgeS005G013082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082E0LogP6 = N3.frac (63612801426224735792986426353091625821916862458150453458550799617707508782819977440408682575881571779710435884295630420987733201) (1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625) := by simp only [q11EdgeS005G013082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (505057064037 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1054812877925 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-44698749851 : Int) * 1 < (0 : Int) * 1054812877925 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082E0LogY) = N3.frac (44698749851) (1054812877925) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-44698749851) (1054812877925))
  have hInt18 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-44698749851 : Int) * (168907754500436579049506100866495689237662260952457464364167341423612268220149959165004170477148018853730747061603255210884 : Int) * (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 : Int) = (-7549965466309134117224060547729865160204098290336981203331662762197755001987200022424386249529798606643142421013957191678616168578284 : Int) * 1054812877925 * 168806602062868203328719219946618383747422733820131278790806836202227048842125668895353956045188096714148278331756591796875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0) = N3.frac (-7549965466309134117224060547729865160204098290336981203331662762197755001987200022424386249529798606643142421013957191678616168578284) (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7549965466309134117224060547729865160204098290336981203331662762197755001987200022424386249529798606643142421013957191678616168578284 : Int) * (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 : Int) = (-15099930932618268234448121095459730320408196580673962406663325524395510003974400044848772499059597213286284842027914383357232337156568 : Int) * 1 * 178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) = N3.frac (-15099930932618268234448121095459730320408196580673962406663325524395510003974400044848772499059597213286284842027914383357232337156568) (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2001153963484147944810864143815276082587850677836687371979942916306198724639102844085120017372942591491242929892780399354789958161975786443054676055908203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44698749851 : Int) * (63612801426224735792986426353091625821916862458150453458550799617707508782819977440408682575881571779710435884295630420987733201 : Int) * (2001153963484147944810864143815276082587850677836687371979942916306198724639102844085120017372942591491242929892780399354789958161975786443054676055908203125 : Int) = (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051 : Int) * 1054812877925 * 1897164895655014283950551289260584311222634220795306727891115983225635612102401270638260175536852048801500159114376029914538226187229156494140625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) = N3.frac (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051) (2001153963484147944810864143815276082587850677836687371979942916306198724639102844085120017372942591491242929892780399354789958161975786443054676055908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1054812877925 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-44698749851 : Int) * (-44698749851 : Int) * (1112630207436420952305625 : Int) = (1997978238242272522201 : Int) * 1054812877925 * 1054812877925 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) = N3.frac (1997978238242272522201) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082E0LogY ^ 2) = (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogY) := pow_two q11EdgeS005G013082E0LogY
  have hBridge39 : (q11EdgeS005G013082E0LogY ^ 2) = N3.frac (1997978238242272522201) (1112630207436420952305625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1112630207436420952305625 - (1997978238242272522201 : Int) * 1) * (1112630207436420952305625 : Int) = (1110632229198178679783424 : Int) * 1 * 1112630207436420952305625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2)) = N3.frac (1110632229198178679783424) (1112630207436420952305625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2001153963484147944810864143815276082587850677836687371979942916306198724639102844085120017372942591491242929892780399354789958161975786443054676055908203125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1112630207436420952305625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1997560440637391987369168415628766349594062895880794232529416833411789983568787847898679987816331687964622642261776053562393827585556480000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1110632229198178679783424 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051 : Int) * 1112630207436420952305625 * (1997560440637391987369168415628766349594062895880794232529416833411789983568787847898679987816331687964622642261776053562393827585556480000000000000000000000 : Int) = (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051 : Int) * 2001153963484147944810864143815276082587850677836687371979942916306198724639102844085120017372942591491242929892780399354789958161975786443054676055908203125 * (1110632229198178679783424 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))) = N3.frac (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051) (1997560440637391987369168415628766349594062895880794232529416833411789983568787847898679987816331687964622642261776053562393827585556480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1997560440637391987369168415628766349594062895880794232529416833411789983568787847898679987816331687964622642261776053562393827585556480000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051 : Int) * (998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000 : Int) = (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051 : Int) * 1 * 1997560440637391987369168415628766349594062895880794232529416833411789983568787847898679987816331687964622642261776053562393827585556480000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2)))) = N3.frac (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051) (998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G013082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G013082E0LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1010114128075 : Int) * 549755813888 - (505057064037 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082E0LogUp - q11EdgeS005G013082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1010114128074 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (505057064037 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1010114128074 : Int) = (1 : Int) * 1099511627776 * (505057064037 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082E0LogUp - q11EdgeS005G013082E0LogDown) / q11EdgeS005G013082E0LogDown) = N3.frac (1) (1010114128074) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-15099930932618268234448121095459730320408196580673962406663325524395510003974400044848772499059597213286284842027914383357232337156568 : Int) * 998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000 - (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051 : Int) * 178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375) * (6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 : Int) = (-559015665081078699846263342530842516078103740247103038293258697587827701020647273396735195059986400170490327458591788289106282774501843478208265791382224431 : Int) * 178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 * 998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) = N3.frac (-559015665081078699846263342530842516078103740247103038293258697587827701020647273396735195059986400170490327458591788289106282774501843478208265791382224431) (6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-559015665081078699846263342530842516078103740247103038293258697587827701020647273396735195059986400170490327458591788289106282774501843478208265791382224431 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000) * (6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 : Int) = (4010175513424359150271350134377284009026228101484006182466669059549679990946892299021066019959529469282808885264207876885308261817656673681386585879924703697 : Int) * 6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) + ((q11EdgeS005G013082E0LogK : Rat) * L2.lo)) = N3.frac (4010175513424359150271350134377284009026228101484006182466669059549679990946892299021066019959529469282808885264207876885308261817656673681386585879924703697) (6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-15099930932618268234448121095459730320408196580673962406663325524395510003974400044848772499059597213286284842027914383357232337156568 : Int) * 998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000 + (2843412698272155496519266391795276783096754108335640075265979989087934365167655657974290961667792702781977650806304363520076506691026503051 : Int) * 178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375) * (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Int) = (-2795078325405393311566078626691949810118936842747247507080522337786893537548557087180007874234658574549248167218640557835006460656421225065991887349161920789 : Int) * 178059377734674251333140385196153602232331020162383903482641472927235190683442115782023962037558807643003981532304088513851165771484375 * 998780220318695993684584207814383174797031447940397116264708416705894991784393923949339993908165843982311321130888026781196913792778240000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) = N3.frac (-2795078325405393311566078626691949810118936842747247507080522337786893537548557087180007874234658574549248167218640557835006460656421225065991887349161920789) (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1010114128074 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2795078325405393311566078626691949810118936842747247507080522337786893537548557087180007874234658574549248167218640557835006460656421225065991887349161920789 : Int) * 1010114128074 + (1 : Int) * 32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000) * (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Int) = (-2795078325372763585523773070438547256288779092706481455861588770859756870672151987161417675792297470265955981511826394896167675474807145065991887349161920789 : Int) * 32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 * 1010114128074 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) + ((q11EdgeS005G013082E0LogUp - q11EdgeS005G013082E0LogDown) / q11EdgeS005G013082E0LogDown)) = N3.frac (-2795078325372763585523773070438547256288779092706481455861588770859756870672151987161417675792297470265955981511826394896167675474807145065991887349161920789) (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2795078325372763585523773070438547256288779092706481455861588770859756870672151987161417675792297470265955981511826394896167675474807145065991887349161920789 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000) * (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Int) = (20050877567154425665097254061372602337024471394806939292706352052609814694002281252678882934034166876490868301901141403827321321083304745615761869162534401771 : Int) * 32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) + ((q11EdgeS005G013082E0LogUp - q11EdgeS005G013082E0LogDown) / q11EdgeS005G013082E0LogDown)) + ((q11EdgeS005G013082E0LogK : Rat) * L2.hi)) = N3.frac (20050877567154425665097254061372602337024471394806939292706352052609814694002281252678882934034166876490868301901141403827321321083304745615761869162534401771) (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (668881737812 : Int) * 6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 ≤ (4010175513424359150271350134377284009026228101484006182466669059549679990946892299021066019959529469282808885264207876885308261817656673681386585879924703697 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4010175513424359150271350134377284009026228101484006182466669059549679990946892299021066019959529469282808885264207876885308261817656673681386585879924703697 : Int) * 1099511627776 < ((668881737812 : Int)+1) * 6591949454103393558318255771574928953660407556406620967347075550258906945776999898065643959793894570283254719463860976755899631032336384000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) + ((q11EdgeS005G013082E0LogK : Rat) * L2.lo))) = N3.frac (668881737812) 1099511627776 := root129_rdn_cert (668881737812 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((668881737814 : Int)-1) * 32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 < (20050877567154425665097254061372602337024471394806939292706352052609814694002281252678882934034166876490868301901141403827321321083304745615761869162534401771 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (20050877567154425665097254061372602337024471394806939292706352052609814694002281252678882934034166876490868301901141403827321321083304745615761869162534401771 : Int) * 1099511627776 ≤ (668881737814 : Int) * 32959747270516967791591278857874644768302037782033104836735377751294534728884999490328219798969472851416273597319304883779498155161681920000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) + ((q11EdgeS005G013082E0LogUp - q11EdgeS005G013082E0LogDown) / q11EdgeS005G013082E0LogDown)) + ((q11EdgeS005G013082E0LogK : Rat) * L2.hi))) = N3.frac (668881737814) 1099511627776 := root129_rup_cert (668881737814 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082E0LogPositive.lo = N3.frac (167220434453) (274877906944) := by simp only [q11EdgeS005G013082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082E0LogPositive.hi = N3.frac (334440868907) (549755813888) := by simp only [q11EdgeS005G013082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (668881737812 : Int) * 274877906944 = (167220434453 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) + ((q11EdgeS005G013082E0LogK : Rat) * L2.lo))) = q11EdgeS005G013082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (668881737814 : Int) * 549755813888 = (334440868907 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082E0LogY * q11EdgeS005G013082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082E0LogY) * q11EdgeS005G013082E0LogP6) / ((1 : Rat) - (q11EdgeS005G013082E0LogY ^ 2))))) + ((q11EdgeS005G013082E0LogUp - q11EdgeS005G013082E0LogDown) / q11EdgeS005G013082E0LogDown)) + ((q11EdgeS005G013082E0LogK : Rat) * L2.hi))) = q11EdgeS005G013082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082E0LogValue : QI := ⟨((167220434453 : Rat) / 274877906944), ((334440868907 : Rat) / 549755813888)⟩
theorem q11EdgeS005G013082E0LogValue_exact : logI q11EdgeS005G013082E0LogArgument = q11EdgeS005G013082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082E0LogArgument q11EdgeS005G013082E0LogK q11EdgeS005G013082E0LogPositive q11EdgeS005G013082E0LogValue q11EdgeS005G013082E0LogK_exact q11EdgeS005G013082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E0LogArgument = N3.frac (83424268562241886861467181993832996601761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (83424268562241886861467181993832996601761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082E0LogPositive.lo = N3.frac (167220434453) (274877906944) := by simp only [q11EdgeS005G013082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082E0LogPositive.hi = N3.frac (334440868907) (549755813888) := by simp only [q11EdgeS005G013082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082E0LogValue.lo = N3.frac (167220434453) (274877906944) := by simp only [q11EdgeS005G013082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082E0LogValue.hi = N3.frac (334440868907) (549755813888) := by simp only [q11EdgeS005G013082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (167220434453 : Int) * 274877906944 = (167220434453 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082E0LogPositive.lo = q11EdgeS005G013082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (334440868907 : Int) * 549755813888 = (334440868907 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082E0LogPositive.hi = q11EdgeS005G013082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082E0AtanMagnitude : Rat := ((167729522561488249681 : Rat) / 235140544831250000000)
def q11EdgeS005G013082E0AtanReduced : Rat := ((167729522561488249681 : Rat) / 235140544831250000000)
def q11EdgeS005G013082E0AtanRatio : Rat := ((-34503544247797001276 : Rat) / 1443750747009464749043)
def q11EdgeS005G013082E0AtanDown : Rat := ((-26276729677 : Rat) / 1099511627776)
def q11EdgeS005G013082E0AtanUp : Rat := ((-6569182419 : Rat) / 274877906944)
def q11EdgeS005G013082E0AtanIndex : Nat := 3
theorem q11EdgeS005G013082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082E0AtanArgument = q11EdgeS005G013082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082E0AtanArgument = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 235140544831250000000 ≤ (167729522561488249681 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082E0AtanMagnitude = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (167729522561488249681 : Int) * 235140544831250000000 = (167729522561488249681 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082E0AtanArgument = q11EdgeS005G013082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082E0AtanMagnitude = q11EdgeS005G013082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G013082E0AtanMagnitude = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (167729522561488249681 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082E0AtanReduced = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (167729522561488249681 : Int) * 235140544831250000000 = (167729522561488249681 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082E0AtanMagnitude = q11EdgeS005G013082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082E0AtanIndex_exact : atIdx q11EdgeS005G013082E0AtanReduced = q11EdgeS005G013082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G013082E0AtanReduced = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 235140544831250000000 ≤ (167729522561488249681 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 235140544831250000000 ≤ (167729522561488249681 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 235140544831250000000 ≤ (167729522561488249681 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G013082E0AtanIndex]
theorem q11EdgeS005G013082E0AtanRatio_exact : (q11EdgeS005G013082E0AtanReduced - (q11EdgeS005G013082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082E0AtanReduced * ((q11EdgeS005G013082E0AtanIndex : Rat) / 4)) = q11EdgeS005G013082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G013082E0AtanReduced = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G013082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G013082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G013082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((167729522561488249681 : Int) * 4 - (3 : Int) * 235140544831250000000) * (235140544831250000000 : Int) = (-8625886061949250319 : Int) * 235140544831250000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082E0AtanReduced - ((q11EdgeS005G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8625886061949250319) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (167729522561488249681 : Int) * (3 : Int) * (940562179325000000000 : Int) = (503188567684464749043 : Int) * 235140544831250000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082E0AtanReduced * ((q11EdgeS005G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (503188567684464749043) (940562179325000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 940562179325000000000 + (503188567684464749043 : Int) * 1) * (940562179325000000000 : Int) = (1443750747009464749043 : Int) * 1 * 940562179325000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082E0AtanReduced * ((q11EdgeS005G013082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1443750747009464749043) (940562179325000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (940562179325000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1443750747009464749043 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1443750747009464749043 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-8625886061949250319 : Int) * 940562179325000000000 * (1443750747009464749043 : Int) = (-34503544247797001276 : Int) * 235140544831250000000 * (1443750747009464749043 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082E0AtanReduced - ((q11EdgeS005G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082E0AtanReduced * ((q11EdgeS005G013082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-34503544247797001276) (1443750747009464749043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082E0AtanRatio = N3.frac (-34503544247797001276) (1443750747009464749043) := by simp only [q11EdgeS005G013082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1443750747009464749043 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1443750747009464749043 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-34503544247797001276 : Int) * 1443750747009464749043 = (-34503544247797001276 : Int) * 1443750747009464749043 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082E0AtanReduced - ((q11EdgeS005G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082E0AtanReduced * ((q11EdgeS005G013082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082E0AtanDown_exact : rdn q11EdgeS005G013082E0AtanRatio = q11EdgeS005G013082E0AtanDown := by
  have hBridge1 : q11EdgeS005G013082E0AtanRatio = N3.frac (-34503544247797001276) (1443750747009464749043) := by simp only [q11EdgeS005G013082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1443750747009464749043 : Nat) := by decide +kernel
  have hInt3 : (-26276729677 : Int) * 1443750747009464749043 ≤ (-34503544247797001276 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-34503544247797001276 : Int) * 1099511627776 < ((-26276729677 : Int)+1) * 1443750747009464749043 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082E0AtanRatio) = N3.frac (-26276729677) 1099511627776 := root129_rdn_cert (-26276729677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26276729677 : Int) * 1099511627776 = (-26276729677 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082E0AtanRatio) = q11EdgeS005G013082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082E0AtanUp_exact : rup q11EdgeS005G013082E0AtanRatio = q11EdgeS005G013082E0AtanUp := by
  have hBridge1 : q11EdgeS005G013082E0AtanRatio = N3.frac (-34503544247797001276) (1443750747009464749043) := by simp only [q11EdgeS005G013082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1443750747009464749043 : Nat) := by decide +kernel
  have hInt3 : ((-26276729676 : Int)-1) * 1443750747009464749043 < (-34503544247797001276 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-34503544247797001276 : Int) * 1099511627776 ≤ (-26276729676 : Int) * 1443750747009464749043 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082E0AtanRatio) = N3.frac (-26276729676) 1099511627776 := root129_rup_cert (-26276729676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082E0AtanUp = N3.frac (-6569182419) (274877906944) := by simp only [q11EdgeS005G013082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-26276729676 : Int) * 274877906944 = (-6569182419 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082E0AtanRatio) = q11EdgeS005G013082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082E0AtanH0 : Rat := ((813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023 : Rat) / (315 * 2 ^ 400))
def q11EdgeS005G013082E0AtanH1 : Rat := ((224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673 : Rat) / (315 * 2 ^ 320))
def q11EdgeS005G013082E0AtanH2 : Rat := ((111265974935903981285278369385993430752903668002811911963071484469616806583 : Rat) / (315 * 2 ^ 240))
def q11EdgeS005G013082E0AtanH3 : Rat := ((13147674406774580686240325917286051504875707424109 : Rat) / (63 * 2 ^ 160))
def q11EdgeS005G013082E0AtanH4 : Rat := ((1208360892459841611731725 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G013082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082E0AtanP1 : Rat := ((690466522518132524329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G013082E0AtanP2 : Rat := ((476744018718282808285511340243541776900241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G013082E0AtanP3 : Rat := ((329175784735732210326545696650612070934951650736694010138463289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G013082E0AtanP4 : Rat := ((227284859383658388680646927743063048994026867178768760910306305561606760746465858081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G013082E0AtanP5 : Rat := ((156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G013082E0AtanP6 : Rat := ((108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G013082E0AtanH6_exact : hsum (-q11EdgeS005G013082E0AtanDown ^ 2) 6 0 = q11EdgeS005G013082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge8 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (-690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082E0AtanH5_exact : hsum (-q11EdgeS005G013082E0AtanDown ^ 2) 5 1 = q11EdgeS005G013082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge8 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (-690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-690466522518132524329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH6)) = q11EdgeS005G013082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E0AtanDown ^ 2) 5 0 q11EdgeS005G013082E0AtanH6 q11EdgeS005G013082E0AtanH5 q11EdgeS005G013082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_804ee9cad290e4f8 : q11EdgeS005G013082E0AtanH4 = N3.frac (1208360892459841611731725) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanH4_exact : hsum (-q11EdgeS005G013082E0AtanDown ^ 2) 4 2 = q11EdgeS005G013082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge8 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (-690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E0AtanH4 = N3.frac (1208360892459841611731725) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_804ee9cad290e4f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-690466522518132524329 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-62769683865284774939 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH5) = N3.frac (-62769683865284774939) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-62769683865284774939 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208360892459841611731725 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH5)) = N3.frac (1208360892459841611731725) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208360892459841611731725 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208360892459841611731725 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH5)) = q11EdgeS005G013082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E0AtanDown ^ 2) 4 1 q11EdgeS005G013082E0AtanH5 q11EdgeS005G013082E0AtanH4 q11EdgeS005G013082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b1a4c46fb56649ff : q11EdgeS005G013082E0AtanH3 = N3.frac (13147674406774580686240325917286051504875707424109) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanH3_exact : hsum (-q11EdgeS005G013082E0AtanDown ^ 2) 3 3 = q11EdgeS005G013082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge8 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (-690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E0AtanH3 = N3.frac (13147674406774580686240325917286051504875707424109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1a4c46fb56649ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E0AtanH4 = N3.frac (1208360892459841611731725) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_804ee9cad290e4f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-690466522518132524329 : Int) * (1208360892459841611731725 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-834332743363653941833939594356524575383637525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH4) = N3.frac (-834332743363653941833939594356524575383637525) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-834332743363653941833939594356524575383637525 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13147674406774580686240325917286051504875707424109 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH4)) = N3.frac (13147674406774580686240325917286051504875707424109) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13147674406774580686240325917286051504875707424109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13147674406774580686240325917286051504875707424109 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH4)) = q11EdgeS005G013082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E0AtanDown ^ 2) 3 2 q11EdgeS005G013082E0AtanH4 q11EdgeS005G013082E0AtanH3 q11EdgeS005G013082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d49ff53cb264869a : q11EdgeS005G013082E0AtanH2 = N3.frac (111265974935903981285278369385993430752903668002811911963071484469616806583) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanH2_exact : hsum (-q11EdgeS005G013082E0AtanDown ^ 2) 2 4 = q11EdgeS005G013082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge8 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (-690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E0AtanH2 = N3.frac (111265974935903981285278369385993430752903668002811911963071484469616806583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d49ff53cb264869a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E0AtanH3 = N3.frac (13147674406774580686240325917286051504875707424109) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1a4c46fb56649ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-690466522518132524329 : Int) * (13147674406774580686240325917286051504875707424109 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-9078029026846295693874632162087148845563500070416479717941242363647861 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH3) = N3.frac (-9078029026846295693874632162087148845563500070416479717941242363647861) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-9078029026846295693874632162087148845563500070416479717941242363647861 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111265974935903981285278369385993430752903668002811911963071484469616806583 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH3)) = N3.frac (111265974935903981285278369385993430752903668002811911963071484469616806583) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111265974935903981285278369385993430752903668002811911963071484469616806583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111265974935903981285278369385993430752903668002811911963071484469616806583 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH3)) = q11EdgeS005G013082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E0AtanDown ^ 2) 2 3 q11EdgeS005G013082E0AtanH3 q11EdgeS005G013082E0AtanH2 q11EdgeS005G013082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7a42beb06f8aaef1 : q11EdgeS005G013082E0AtanH1 = N3.frac (224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanH1_exact : hsum (-q11EdgeS005G013082E0AtanDown ^ 2) 1 5 = q11EdgeS005G013082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge8 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (-690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E0AtanH1 = N3.frac (224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a42beb06f8aaef1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E0AtanH2 = N3.frac (111265974935903981285278369385993430752903668002811911963071484469616806583) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d49ff53cb264869a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-690466522518132524329 : Int) * (111265974935903981285278369385993430752903668002811911963071484469616806583 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-76825430788583315349466419310680615062230927098357263622172442134730473190630590024173534857807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH2) = N3.frac (-76825430788583315349466419310680615062230927098357263622172442134730473190630590024173534857807) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-76825430788583315349466419310680615062230927098357263622172442134730473190630590024173534857807 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH2)) = N3.frac (224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH2)) = q11EdgeS005G013082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E0AtanDown ^ 2) 1 4 q11EdgeS005G013082E0AtanH2 q11EdgeS005G013082E0AtanH1 q11EdgeS005G013082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ced3db2d47078dfa : q11EdgeS005G013082E0AtanH0 = N3.frac (813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanH0_exact : hsum (-q11EdgeS005G013082E0AtanDown ^ 2) 0 6 = q11EdgeS005G013082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge8 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (-690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082E0AtanH0 = N3.frac (813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ced3db2d47078dfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082E0AtanH1 = N3.frac (224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7a42beb06f8aaef1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-690466522518132524329 : Int) * (224201813340906975336127812728492291418221743920350183580817196379198340733776627162386845593482673 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-154803846399755491091339351971381449640549103004199571924836004834123453815268230671463924480749971601748033512012451417 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH1) = N3.frac (-154803846399755491091339351971381449640549103004199571924836004834123453815268230671463924480749971601748033512012451417) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-154803846399755491091339351971381449640549103004199571924836004834123453815268230671463924480749971601748033512012451417 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH1)) = N3.frac (813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082E0AtanDown ^ 2)) * q11EdgeS005G013082E0AtanH1)) = q11EdgeS005G013082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082E0AtanDown ^ 2) 0 5 q11EdgeS005G013082E0AtanH1 q11EdgeS005G013082E0AtanH0 q11EdgeS005G013082E0AtanH1_exact hBridge33
theorem q11EdgeS005G013082E0AtanP0_exact : (q11EdgeS005G013082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G013082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7727ac648006a321 : q11EdgeS005G013082E0AtanP1 = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanP1_exact : (q11EdgeS005G013082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G013082E0AtanP1 = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7727ac648006a321
  have hBridge2 : q11EdgeS005G013082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge10 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (690466522518132524329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E0AtanP0 * (q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (690466522518132524329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (690466522518132524329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E0AtanP0 * (q11EdgeS005G013082E0AtanDown ^ 2)) = q11EdgeS005G013082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0AtanDown ^ 2) 0 q11EdgeS005G013082E0AtanP0 q11EdgeS005G013082E0AtanP1 q11EdgeS005G013082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_157b187457b966b3 : q11EdgeS005G013082E0AtanP2 = N3.frac (476744018718282808285511340243541776900241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanP2_exact : (q11EdgeS005G013082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G013082E0AtanP2 = N3.frac (476744018718282808285511340243541776900241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_157b187457b966b3
  have hBridge2 : q11EdgeS005G013082E0AtanP1 = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7727ac648006a321
  have hBridge3 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge10 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (690466522518132524329 : Int) * (690466522518132524329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (476744018718282808285511340243541776900241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E0AtanP1 * (q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (476744018718282808285511340243541776900241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476744018718282808285511340243541776900241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (476744018718282808285511340243541776900241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E0AtanP1 * (q11EdgeS005G013082E0AtanDown ^ 2)) = q11EdgeS005G013082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0AtanDown ^ 2) 1 q11EdgeS005G013082E0AtanP1 q11EdgeS005G013082E0AtanP2 q11EdgeS005G013082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9dbfeb9858269b17 : q11EdgeS005G013082E0AtanP3 = N3.frac (329175784735732210326545696650612070934951650736694010138463289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanP3_exact : (q11EdgeS005G013082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G013082E0AtanP3 = N3.frac (329175784735732210326545696650612070934951650736694010138463289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dbfeb9858269b17
  have hBridge2 : q11EdgeS005G013082E0AtanP2 = N3.frac (476744018718282808285511340243541776900241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_157b187457b966b3
  have hBridge3 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge10 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476744018718282808285511340243541776900241 : Int) * (690466522518132524329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (329175784735732210326545696650612070934951650736694010138463289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E0AtanP2 * (q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (329175784735732210326545696650612070934951650736694010138463289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329175784735732210326545696650612070934951650736694010138463289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (329175784735732210326545696650612070934951650736694010138463289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E0AtanP2 * (q11EdgeS005G013082E0AtanDown ^ 2)) = q11EdgeS005G013082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0AtanDown ^ 2) 2 q11EdgeS005G013082E0AtanP2 q11EdgeS005G013082E0AtanP3 q11EdgeS005G013082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6056dd9d24aaf35e : q11EdgeS005G013082E0AtanP4 = N3.frac (227284859383658388680646927743063048994026867178768760910306305561606760746465858081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanP4_exact : (q11EdgeS005G013082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G013082E0AtanP4 = N3.frac (227284859383658388680646927743063048994026867178768760910306305561606760746465858081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6056dd9d24aaf35e
  have hBridge2 : q11EdgeS005G013082E0AtanP3 = N3.frac (329175784735732210326545696650612070934951650736694010138463289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dbfeb9858269b17
  have hBridge3 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge10 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329175784735732210326545696650612070934951650736694010138463289 : Int) * (690466522518132524329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (227284859383658388680646927743063048994026867178768760910306305561606760746465858081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E0AtanP3 * (q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (227284859383658388680646927743063048994026867178768760910306305561606760746465858081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (227284859383658388680646927743063048994026867178768760910306305561606760746465858081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (227284859383658388680646927743063048994026867178768760910306305561606760746465858081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E0AtanP3 * (q11EdgeS005G013082E0AtanDown ^ 2)) = q11EdgeS005G013082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0AtanDown ^ 2) 3 q11EdgeS005G013082E0AtanP3 q11EdgeS005G013082E0AtanP4 q11EdgeS005G013082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b934c87ceda9847e : q11EdgeS005G013082E0AtanP5 = N3.frac (156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanP5_exact : (q11EdgeS005G013082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G013082E0AtanP5 = N3.frac (156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b934c87ceda9847e
  have hBridge2 : q11EdgeS005G013082E0AtanP4 = N3.frac (227284859383658388680646927743063048994026867178768760910306305561606760746465858081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6056dd9d24aaf35e
  have hBridge3 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge10 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (227284859383658388680646927743063048994026867178768760910306305561606760746465858081 : Int) * (690466522518132524329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E0AtanP4 * (q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E0AtanP4 * (q11EdgeS005G013082E0AtanDown ^ 2)) = q11EdgeS005G013082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0AtanDown ^ 2) 4 q11EdgeS005G013082E0AtanP4 q11EdgeS005G013082E0AtanP5 q11EdgeS005G013082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44c946a9b485f8ab : q11EdgeS005G013082E0AtanP6 = N3.frac (108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanP6_exact : (q11EdgeS005G013082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G013082E0AtanP6 = N3.frac (108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44c946a9b485f8ab
  have hBridge2 : q11EdgeS005G013082E0AtanP5 = N3.frac (156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b934c87ceda9847e
  have hBridge3 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26276729677 : Int) * (-26276729677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (690466522518132524329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082E0AtanDown ^ 2) = (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanDown) := pow_two q11EdgeS005G013082E0AtanDown
  have hBridge10 : (q11EdgeS005G013082E0AtanDown ^ 2) = N3.frac (690466522518132524329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156932586479657349202667176926838285565913050049358963322171805360416342877539727791732767694921593752649 : Int) * (690466522518132524329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082E0AtanP5 * (q11EdgeS005G013082E0AtanDown ^ 2)) = N3.frac (108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082E0AtanP5 * (q11EdgeS005G013082E0AtanDown ^ 2)) = q11EdgeS005G013082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082E0AtanDown ^ 2) 5 q11EdgeS005G013082E0AtanP5 q11EdgeS005G013082E0AtanP6 q11EdgeS005G013082E0AtanP5_exact hBridge19
def q11EdgeS005G013082E0AtanSeries : QI := ⟨((-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303 : Rat) / (4095 * 2 ^ 520)), ((-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS005G013082E0AtanShifted : QI := ⟨((830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Rat) / (390529632568359375 * 2 ^ 520)), ((830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G013082E0AtanPositive : QI := ⟨((830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Rat) / (390529632568359375 * 2 ^ 520)), ((830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS005G013082E0AtanValue : QI := ⟨((340632611391 : Rat) / 549755813888), ((5322384553 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_8ae3d2353fe49ae3 : q11EdgeS005G013082E0AtanSeries.lo = N3.frac (-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e994962a066924a : q11EdgeS005G013082E0AtanSeries.hi = N3.frac (-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanSeries_exact : atser q11EdgeS005G013082E0AtanRatio = q11EdgeS005G013082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082E0AtanRatio q11EdgeS005G013082E0AtanDown q11EdgeS005G013082E0AtanUp q11EdgeS005G013082E0AtanH0 q11EdgeS005G013082E0AtanP6 q11EdgeS005G013082E0AtanSeries
    q11EdgeS005G013082E0AtanDown_exact q11EdgeS005G013082E0AtanUp_exact q11EdgeS005G013082E0AtanH0_exact q11EdgeS005G013082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E0AtanDown = N3.frac (-26276729677) (1099511627776) := by simp only [q11EdgeS005G013082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082E0AtanUp = N3.frac (-6569182419) (274877906944) := by simp only [q11EdgeS005G013082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082E0AtanH0 = N3.frac (813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ced3db2d47078dfa
  have hBridge7 : q11EdgeS005G013082E0AtanP6 = N3.frac (108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_44c946a9b485f8ab
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-26276729677 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-26276729677 : Int) * (813253907750976450250523199828977358964216775638201206969732861305469877481489708077666822358762666930707751137903447962023 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-21369653092736303216026037049723090692856116929473572270078798717427565292047414630414494411992786111137794866939278050624314933056571 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanH0) = N3.frac (-21369653092736303216026037049723090692856116929473572270078798717427565292047414630414494411992786111137794866939278050624314933056571) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G013082E0AtanDown) = N3.frac (26276729677) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-26276729677) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (26276729677 : Int) * (108356697256385110837889036725567279291873570871021904672383609648047030344638101154750523341460485603843951241569862400697521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2847259642498559119694893187359656632428921804638544021821887357967220927348671530437961046217835946589357618866299799413215015561030717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G013082E0AtanDown) * q11EdgeS005G013082E0AtanP6) = N3.frac (2847259642498559119694893187359656632428921804638544021821887357967220927348671530437961046217835946589357618866299799413215015561030717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2847259642498559119694893187359656632428921804638544021821887357967220927348671530437961046217835946589357618866299799413215015561030717 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2847259642498559119694893187359656632428921804638544021821887357967220927348671530437961046217835946589357618866299799413215015561030717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G013082E0AtanDown) * q11EdgeS005G013082E0AtanP6) / (13 : Rat)) = N3.frac (2847259642498559119694893187359656632428921804638544021821887357967220927348671530437961046217835946589357618866299799413215015561030717) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-21369653092736303216026037049723090692856116929473572270078798717427565292047414630414494411992786111137794866939278050624314933056571 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2847259642498559119694893187359656632428921804638544021821887357967220927348671530437961046217835946589357618866299799413215015561030717 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanH0) - (((-q11EdgeS005G013082E0AtanDown) * q11EdgeS005G013082E0AtanP6) / (13 : Rat))) = N3.frac (-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-21369653092736303216026037049723090692856116929473572270078798717427565292047414630414494411992786111137794866939278050624314933056571 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2847259642498559119694893187359656632428921804638544021821887357967220927348671530437961046217835946589357618866299799413215015561030717 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-335846229940214897287064395808848877550423108263321004752039551477253317349362324531707744392698762974938391883531963497753989899703042414646597035288919396593 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanH0) + (((-q11EdgeS005G013082E0AtanDown) * q11EdgeS005G013082E0AtanP6) / (13 : Rat))) = N3.frac (-335846229940214897287064395808848877550423108263321004752039551477253317349362324531707744392698762974938391883531963497753989899703042414646597035288919396593) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-6569182419 : Int) * 1099511627776 - (-26276729677 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G013082E0AtanUp - q11EdgeS005G013082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-335846229940214897287064395808848877550423108263321004752039551477253317349362324531707744392698762974938391883531963497753989899703042414646597035288919396593 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanH0) + (((-q11EdgeS005G013082E0AtanDown) * q11EdgeS005G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G013082E0AtanUp - q11EdgeS005G013082E0AtanDown)) = N3.frac (-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G013082E0AtanSeries.lo = N3.frac (-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ae3d2353fe49ae3
  have hBridge53 : q11EdgeS005G013082E0AtanSeries.hi = N3.frac (-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e994962a066924a
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanH0) - (((-q11EdgeS005G013082E0AtanDown) * q11EdgeS005G013082E0AtanP6) / (13 : Rat))) = q11EdgeS005G013082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G013082E0AtanDown * q11EdgeS005G013082E0AtanH0) + (((-q11EdgeS005G013082E0AtanDown) * q11EdgeS005G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G013082E0AtanUp - q11EdgeS005G013082E0AtanDown)) = q11EdgeS005G013082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6f524ea99055f00a : q11EdgeS005G013082E0AtanShifted.lo = N3.frac (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bfb1c4c744fff30 : q11EdgeS005G013082E0AtanShifted.hi = N3.frac (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanShifted_exact : atanS q11EdgeS005G013082E0AtanReduced = q11EdgeS005G013082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082E0AtanReduced q11EdgeS005G013082E0AtanRatio q11EdgeS005G013082E0AtanIndex q11EdgeS005G013082E0AtanSeries q11EdgeS005G013082E0AtanShifted
    q11EdgeS005G013082E0AtanIndex_exact q11EdgeS005G013082E0AtanRatio_exact q11EdgeS005G013082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082E0AtanSeries.lo = N3.frac (-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ae3d2353fe49ae3
  have hBridge9 : q11EdgeS005G013082E0AtanSeries.hi = N3.frac (-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e994962a066924a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-335846229940214897288858169383622969795830890971357588430469772214175600083110113567227093576928426039114307342649200144105285199588811288276922495092368748303 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G013082E0AtanSeries.lo) = N3.frac (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-335846229927431336973520407621341236894420092241280495357826494614485069599696427261240804178306109482893392261632472214811829778946182954239911506959661125873 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G013082E0AtanSeries.hi) = N3.frac (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082E0AtanShifted.lo = N3.frac (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f524ea99055f00a
  have hBridge21 : q11EdgeS005G013082E0AtanShifted.hi = N3.frac (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bfb1c4c744fff30
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G013082E0AtanSeries.lo) = q11EdgeS005G013082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G013082E0AtanSeries.hi) = q11EdgeS005G013082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5527659f350eaa1b : q11EdgeS005G013082E0AtanPositive.lo = N3.frac (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d32f9685a67669d : q11EdgeS005G013082E0AtanPositive.hi = N3.frac (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082E0AtanPositive_exact : atanP q11EdgeS005G013082E0AtanMagnitude = q11EdgeS005G013082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082E0AtanMagnitude q11EdgeS005G013082E0AtanReduced q11EdgeS005G013082E0AtanShifted q11EdgeS005G013082E0AtanPositive
    q11EdgeS005G013082E0AtanReduced_exact q11EdgeS005G013082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E0AtanMagnitude = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (167729522561488249681 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082E0AtanShifted.lo = N3.frac (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f524ea99055f00a
  have hBridge10 : q11EdgeS005G013082E0AtanShifted.hi = N3.frac (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bfb1c4c744fff30
  have hBridge11 : q11EdgeS005G013082E0AtanPositive.lo = N3.frac (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5527659f350eaa1b
  have hBridge12 : q11EdgeS005G013082E0AtanPositive.hi = N3.frac (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d32f9685a67669d
  have hInt13 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082E0AtanShifted.lo = q11EdgeS005G013082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082E0AtanShifted.hi = q11EdgeS005G013082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082E0AtanValue_exact : atanI q11EdgeS005G013082E0AtanArgument = q11EdgeS005G013082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082E0AtanArgument q11EdgeS005G013082E0AtanMagnitude q11EdgeS005G013082E0AtanPositive q11EdgeS005G013082E0AtanValue
    q11EdgeS005G013082E0AtanMagnitude_exact q11EdgeS005G013082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E0AtanArgument = N3.frac (167729522561488249681) (235140544831250000000) := by simp only [q11EdgeS005G013082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 235140544831250000000 ≤ (167729522561488249681 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082E0AtanPositive.lo = N3.frac (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5527659f350eaa1b
  have hBridge10 : q11EdgeS005G013082E0AtanPositive.hi = N3.frac (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d32f9685a67669d
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (681265222782 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 967833075148591051907699750046421687044859361160257133375541061338002837538964834496519064615529764288950335112836037027564307639978732130501345723954782777434490004668678144 rfl
  have hInt13 : (830554491516390691755537616196136898766546917592838893548619374985426102978223629846070468399861735063160567769567237866127852477011199171277779671369105537273777269344859169 : Int) * 1099511627776 < ((681265222782 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 372620378784879043862701430804480165787855556694377897917866753897363952088749395728180038191927988064337762037399812050710158915561336324836686323894689222565509995331321855 rfl
  have hBridge14 : (rdn q11EdgeS005G013082E0AtanPositive.lo) = N3.frac (681265222782) 1099511627776 := root129_rdn_cert (681265222782 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((681265222784 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 967833076810526002994282740087225218249003894845334623275150904324042526697476534944778808650179965902516533283595709388407751125920975024167449043940468350685917683610812415 rfl
  have hInt17 : (830554491517609827071374850213642464056314778064201603136193613417045170009049135125484520320431061208613244155949441552900148392444766732510157511274093583026898199341927391 : Int) * 1099511627776 ≤ (681265222784 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 372620377122944092776118440763676634583711023009300408018256910911324262930237695279920294157277786450771563866640139689866715429619093431170583003909003649314082316389187584 rfl
  have hBridge18 : (rup q11EdgeS005G013082E0AtanPositive.hi) = N3.frac (681265222784) 1099511627776 := root129_rup_cert (681265222784 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082E0AtanValue.lo = N3.frac (340632611391) (549755813888) := by simp only [q11EdgeS005G013082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082E0AtanValue.hi = N3.frac (5322384553) (8589934592) := by simp only [q11EdgeS005G013082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (681265222782 : Int) * 549755813888 = (340632611391 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082E0AtanPositive.lo) = q11EdgeS005G013082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (681265222784 : Int) * 8589934592 = (5322384553 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082E0AtanPositive.hi) = q11EdgeS005G013082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082E0 : EV := ⟨⟨((74779160691 : Rat) / 549755813888), ((74779160693 : Rat) / 549755813888)⟩, ⟨((167220434453 : Rat) / 549755813888), ((334440868907 : Rat) / 1099511627776)⟩, ⟨((340632611391 : Rat) / 549755813888), ((5322384553 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS005G013082E0AtU_exact : edge q11EdgeS005G013082E0U q11EdgeS005G013082Y = q11EdgeS005G013082E0 := by
  refine q11Edge082_exact q11EdgeS005G013082E0U q11EdgeS005G013082Y q11EdgeS005G013082E0LogArgument q11EdgeS005G013082E0AtanArgument q11EdgeS005G013082E0LogValue q11EdgeS005G013082E0AtanValue q11EdgeS005G013082E0
    q11EdgeS005G013082E0LogArgument_exact q11EdgeS005G013082E0AtanArgument_exact q11EdgeS005G013082E0LogValue_exact q11EdgeS005G013082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082E0U = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (167729522561488249681 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082E0LogValue.lo = N3.frac (167220434453) (274877906944) := by simp only [q11EdgeS005G013082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082E0LogValue.hi = N3.frac (334440868907) (549755813888) := by simp only [q11EdgeS005G013082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (167220434453 : Int) * (549755813888 : Int) = (167220434453 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.lo) = N3.frac (167220434453) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (334440868907 : Int) * (1099511627776 : Int) = (334440868907 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.hi) = N3.frac (334440868907) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082E0AtanValue.lo = N3.frac (340632611391) (549755813888) := by simp only [q11EdgeS005G013082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082E0AtanValue.hi = N3.frac (5322384553) (8589934592) := by simp only [q11EdgeS005G013082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((167220434453 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-382535379435 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.lo) - (1 : Rat)) = N3.frac (-382535379435) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (23428566845138973065343926272000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (167729522561488249681 : Int) * (-382535379435 : Int) * (23428566845138973065343926272000 : Int) = (-12832495311102060142003070542047 : Int) * 213081574157867845000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.lo) - (1 : Rat))) = N3.frac (-12832495311102060142003070542047) (23428566845138973065343926272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (340632611391 : Int) * (1464285427821185816583995392 : Int) = (1001206722872139936534609375 : Int) * 42616314831573569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082E0AtanValue.lo) = N3.frac (1001206722872139936534609375) (1464285427821185816583995392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23428566845138973065343926272000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1464285427821185816583995392 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (23428566845138973065343926272000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-12832495311102060142003070542047 : Int) * 1464285427821185816583995392 + (1001206722872139936534609375 : Int) * 23428566845138973065343926272000) * (23428566845138973065343926272000 : Int) = (3186812254852178842550679457953 : Int) * 23428566845138973065343926272000 * 1464285427821185816583995392 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E0AtanValue.lo)) = N3.frac (3186812254852178842550679457953) (23428566845138973065343926272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((334440868907 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-765070758869 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.hi) - (1 : Rat)) = N3.frac (-765070758869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (167729522561488249681 : Int) * (-765070758869 : Int) * (234285668451389730653439262720000 : Int) = (-128324953110852871897469217170789 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.hi) - (1 : Rat))) = N3.frac (-128324953110852871897469217170789) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (22879459809706028384124928 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (5322384553 : Int) * (22879459809706028384124928 : Int) = (15643855044923112396015625 : Int) * 42616314831573569 * 8589934592 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082E0AtanValue.hi) = N3.frac (15643855044923112396015625) (22879459809706028384124928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (22879459809706028384124928 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-128324953110852871897469217170789 : Int) * 22879459809706028384124928 + (15643855044923112396015625 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (31868122549159799037730782829211 : Int) * 234285668451389730653439262720000 * 22879459809706028384124928 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E0AtanValue.hi)) = N3.frac (31868122549159799037730782829211) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23428566845138973065343926272000 : Nat) := by decide +kernel
  have hInt79 : (149558321382 : Int) * 23428566845138973065343926272000 ≤ (3186812254852178842550679457953 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3186812254852178842550679457953 : Int) * 1099511627776 < ((149558321382 : Int)+1) * 23428566845138973065343926272000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E0AtanValue.lo))) = N3.frac (149558321382) 1099511627776 := root129_rdn_cert (149558321382 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt83 : ((149558321386 : Int)-1) * 234285668451389730653439262720000 < (31868122549159799037730782829211 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (31868122549159799037730782829211 : Int) * 1099511627776 ≤ (149558321386 : Int) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E0AtanValue.hi))) = N3.frac (149558321386) 1099511627776 := root129_rup_cert (149558321386 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082E0.g.lo = N3.frac (74779160691) (549755813888) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (149558321382 : Int) * 549755813888 = (74779160691 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E0AtanValue.lo))) = q11EdgeS005G013082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082E0.g.hi = N3.frac (74779160693) (549755813888) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (149558321386 : Int) * 549755813888 = (74779160693 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082E0AtanValue.hi))) = q11EdgeS005G013082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082E0.l.lo = N3.frac (167220434453) (549755813888) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (167220434453 : Int) * 549755813888 = (167220434453 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.lo) = q11EdgeS005G013082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082E0.l.hi = N3.frac (334440868907) (1099511627776) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (334440868907 : Int) * 1099511627776 = (334440868907 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082E0LogValue.hi) = q11EdgeS005G013082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082E0.a.lo = N3.frac (340632611391) (549755813888) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (340632611391 : Int) * 549755813888 = (340632611391 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082E0AtanValue.lo = q11EdgeS005G013082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082E0.a.hi = N3.frac (5322384553) (8589934592) := by simp only [q11EdgeS005G013082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (5322384553 : Int) * 8589934592 = (5322384553 : Int) * 8589934592 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082E0AtanValue.hi = q11EdgeS005G013082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082E0_exact : edge (q11EdgeS005G013082X) q11EdgeS005G013082Y = q11EdgeS005G013082E0 := by
  rw [q11EdgeS005G013082E0U_exact]
  exact q11EdgeS005G013082E0AtU_exact

end Li2Lean.P0.Q11Data
end
