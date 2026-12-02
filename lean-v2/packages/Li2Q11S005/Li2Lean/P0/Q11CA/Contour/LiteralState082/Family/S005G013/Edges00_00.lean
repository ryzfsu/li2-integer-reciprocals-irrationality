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

def q11EdgeS005G013082P00U : Rat := ((114459129022021288431 : Rat) / 213081574157867845000)
def q11EdgeS005G013082P00LogArgument : Rat := ((68391968040016807078001572842161294441761 : Rat) / 45403757245594933818098316484944025000000)
def q11EdgeS005G013082P00AtanArgument : Rat := ((114459129022021288431 : Rat) / 235140544831250000000)
theorem q11EdgeS005G013082P00U_exact : q11EdgeS005G013082X - pinnedEdge 0 = q11EdgeS005G013082P00U := by
  have hBridge1 : q11EdgeS005G013082X = N3.frac (167729522561488249681) (213081574157867845000) := by simp only [q11EdgeS005G013082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((167729522561488249681 : Int) * 32 - (8 : Int) * 213081574157867845000) * (213081574157867845000 : Int) = (114459129022021288431 : Int) * 213081574157867845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082X - pinnedEdge 0) = N3.frac (114459129022021288431) (213081574157867845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G013082P00U = N3.frac (114459129022021288431) (213081574157867845000) := by simp only [q11EdgeS005G013082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (114459129022021288431 : Int) * 213081574157867845000 = (114459129022021288431 : Int) * 213081574157867845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G013082X - pinnedEdge 0) = q11EdgeS005G013082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G013082P00LogArgument_exact : q11EdgeS005G013082P00U ^ 2 + q11EdgeS005G013082Y ^ 2 = q11EdgeS005G013082P00LogArgument := by
  have hBridge1 : q11EdgeS005G013082P00U = N3.frac (114459129022021288431) (213081574157867845000) := by simp only [q11EdgeS005G013082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (114459129022021288431 : Int) * (114459129022021288431 : Int) * (45403757245594933818098316484944025000000 : Int) = (13100892216479715987025010342161294441761 : Int) * 213081574157867845000 * 213081574157867845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P00U * q11EdgeS005G013082P00U) = N3.frac (13100892216479715987025010342161294441761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00U ^ 2) = (q11EdgeS005G013082P00U * q11EdgeS005G013082P00U) := pow_two q11EdgeS005G013082P00U
  have hBridge8 : (q11EdgeS005G013082P00U ^ 2) = N3.frac (13100892216479715987025010342161294441761) (45403757245594933818098316484944025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13100892216479715987025010342161294441761 : Int) * 1816150289823797352723932659397761 + (2211643032941483643639062500000000 : Int) * 45403757245594933818098316484944025000000) * (45403757245594933818098316484944025000000 : Int) = (68391968040016807078001572842161294441761 : Int) * 45403757245594933818098316484944025000000 * 1816150289823797352723932659397761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G013082P00U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = N3.frac (68391968040016807078001572842161294441761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G013082P00LogArgument = N3.frac (68391968040016807078001572842161294441761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68391968040016807078001572842161294441761 : Int) * 45403757245594933818098316484944025000000 = (68391968040016807078001572842161294441761 : Int) * 45403757245594933818098316484944025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G013082P00U ^ 2) + (q11EdgeS005G013082Y ^ 2)) = q11EdgeS005G013082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G013082P00AtanArgument_exact : q11EdgeS005G013082P00U / q11EdgeS005G013082Y = q11EdgeS005G013082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G013082P00U = N3.frac (114459129022021288431) (213081574157867845000) := by simp only [q11EdgeS005G013082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082Y = N3.frac (47028108966250000) (42616314831573569) := by simp only [q11EdgeS005G013082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47028108966250000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (114459129022021288431 : Int) * 42616314831573569 * (235140544831250000000 : Int) = (114459129022021288431 : Int) * 213081574157867845000 * (47028108966250000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P00U / q11EdgeS005G013082Y) = N3.frac (114459129022021288431) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G013082P00AtanArgument = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (114459129022021288431 : Int) * 235140544831250000000 = (114459129022021288431 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P00U / q11EdgeS005G013082Y) = q11EdgeS005G013082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G013082P00LogK : Int := 1
def q11EdgeS005G013082P00LogDown : Rat := ((414050337837 : Rat) / 549755813888)
def q11EdgeS005G013082P00LogUp : Rat := ((828100675675 : Rat) / 1099511627776)
def q11EdgeS005G013082P00LogY : Rat := ((-135705476051 : Rat) / 963806151725)
theorem q11EdgeS005G013082P00LogK_exact : logRed q11EdgeS005G013082P00LogArgument = q11EdgeS005G013082P00LogK := by
  have hBridge1 : q11EdgeS005G013082P00LogArgument = N3.frac (68391968040016807078001572842161294441761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (45403757245594933818098316484944025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (13873664623214046197321825911897017839841 : Int) * 68391968040016807078001572842161294441761 + (-20897989176894030961781057585929673546408 : Int) * 45403757245594933818098316484944025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G013082P00LogArgument.num = (68391968040016807078001572842161294441761 : Int) ∧ q11EdgeS005G013082P00LogArgument.den = (45403757245594933818098316484944025000000 : Nat) := N3.canonical hInt2 (13873664623214046197321825911897017839841) (-20897989176894030961781057585929673546408) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 68391968040016807078001572842161294441761 := by decide +kernel
  have hInt6 : (68391968040016807078001572842161294441761 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 68391968040016807078001572842161294441761 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68391968040016807078001572842161294441761 : Int) * 1 * (45403757245594933818098316484944025000000 : Int) = (68391968040016807078001572842161294441761 : Int) * 45403757245594933818098316484944025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P00LogArgument / pow2z (0 : Int)) = N3.frac (68391968040016807078001572842161294441761) (45403757245594933818098316484944025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4 : Int) * 45403757245594933818098316484944025000000 < (68391968040016807078001572842161294441761 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G013082P00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (135 : Int) - 135 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G013082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G013082P00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68391968040016807078001572842161294441761 : Int) - (Nat.log2 45403757245594933818098316484944025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G013082P00LogArgument (0) he hBridge42
theorem q11EdgeS005G013082P00LogDown_exact : rdn (q11EdgeS005G013082P00LogArgument / pow2z q11EdgeS005G013082P00LogK) = q11EdgeS005G013082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogArgument = N3.frac (68391968040016807078001572842161294441761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90807514491189867636196632969888050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68391968040016807078001572842161294441761 : Int) * 1 * (90807514491189867636196632969888050000000 : Int) = (68391968040016807078001572842161294441761 : Int) * 45403757245594933818098316484944025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P00LogArgument / pow2z q11EdgeS005G013082P00LogK) = N3.frac (68391968040016807078001572842161294441761) (90807514491189867636196632969888050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90807514491189867636196632969888050000000 : Nat) := by decide +kernel
  have hInt17 : (828100675674 : Int) * 90807514491189867636196632969888050000000 ≤ (68391968040016807078001572842161294441761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (68391968040016807078001572842161294441761 : Int) * 1099511627776 < ((828100675674 : Int)+1) * 90807514491189867636196632969888050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G013082P00LogArgument / pow2z q11EdgeS005G013082P00LogK)) = N3.frac (828100675674) 1099511627776 := root129_rdn_cert (828100675674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P00LogDown = N3.frac (414050337837) (549755813888) := by simp only [q11EdgeS005G013082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (828100675674 : Int) * 549755813888 = (414050337837 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G013082P00LogArgument / pow2z q11EdgeS005G013082P00LogK)) = q11EdgeS005G013082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P00LogUp_exact : rup (q11EdgeS005G013082P00LogArgument / pow2z q11EdgeS005G013082P00LogK) = q11EdgeS005G013082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G013082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G013082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G013082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogArgument = N3.frac (68391968040016807078001572842161294441761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (45403757245594933818098316484944025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (90807514491189867636196632969888050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68391968040016807078001572842161294441761 : Int) * 1 * (90807514491189867636196632969888050000000 : Int) = (68391968040016807078001572842161294441761 : Int) * 45403757245594933818098316484944025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P00LogArgument / pow2z q11EdgeS005G013082P00LogK) = N3.frac (68391968040016807078001572842161294441761) (90807514491189867636196632969888050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (90807514491189867636196632969888050000000 : Nat) := by decide +kernel
  have hInt17 : ((828100675675 : Int)-1) * 90807514491189867636196632969888050000000 < (68391968040016807078001572842161294441761 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (68391968040016807078001572842161294441761 : Int) * 1099511627776 ≤ (828100675675 : Int) * 90807514491189867636196632969888050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G013082P00LogArgument / pow2z q11EdgeS005G013082P00LogK)) = N3.frac (828100675675) 1099511627776 := root129_rup_cert (828100675675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G013082P00LogUp = N3.frac (828100675675) (1099511627776) := by simp only [q11EdgeS005G013082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (828100675675 : Int) * 1099511627776 = (828100675675 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G013082P00LogArgument / pow2z q11EdgeS005G013082P00LogK)) = q11EdgeS005G013082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G013082P00LogY_exact : logCoordinate q11EdgeS005G013082P00LogDown = q11EdgeS005G013082P00LogY := by
  have hBridge1 : q11EdgeS005G013082P00LogDown = N3.frac (414050337837) (549755813888) := by simp only [q11EdgeS005G013082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((414050337837 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-135705476051 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G013082P00LogDown - (1 : Rat)) = N3.frac (-135705476051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((414050337837 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963806151725 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G013082P00LogDown + (1 : Rat)) = N3.frac (963806151725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-135705476051 : Int) * 549755813888 * (963806151725 : Int) = (-135705476051 : Int) * 549755813888 * (963806151725 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G013082P00LogDown - (1 : Rat)) / (q11EdgeS005G013082P00LogDown + (1 : Rat))) = N3.frac (-135705476051) (963806151725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G013082P00LogDown = ((q11EdgeS005G013082P00LogDown - (1 : Rat)) / (q11EdgeS005G013082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G013082P00LogDown = N3.frac (-135705476051) (963806151725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-135705476051 : Int) * 963806151725 = (-135705476051 : Int) * 963806151725 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G013082P00LogDown = q11EdgeS005G013082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G013082P00LogH0 : Rat := ((482530878979336880254751677479937458337620111221162656490331339055769316971541615668828114006848015108708647199491606372188 : Rat) / 479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125)
def q11EdgeS005G013082P00LogH1 : Rat := ((174075811198949767149913027855338145600148960338649018869809108589324309600650059713110804913284263 : Rat) / 516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125)
def q11EdgeS005G013082P00LogH2 : Rat := ((112694629200825798465620495934287384225786559204582851707302783605630245088 : Rat) / 555483800757843040004586499217293206912174692317627518337348619905517578125)
def q11EdgeS005G013082P00LogH3 : Rat := ((86765373134789367546824175694457816768545473629663 : Rat) / 597987368687620862343393409700865276578719864453125)
def q11EdgeS005G013082P00LogH4 : Rat := ((10383889065204547736223284 : Rat) / 91963307512192418327086875)
def q11EdgeS005G013082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P00LogP1 : Rat := ((18415976230228534554601 : Rat) / 928922298102953720475625)
def q11EdgeS005G013082P00LogP2 : Rat := ((339148180512342386750583534311106677450269201 : Rat) / 862896635912872817234333924532273126376219140625)
def q11EdgeS005G013082P00LogP3 : Rat := ((6245744830840553694397341021841987888609067778615586472178083143801 : Rat) / 801563926057493564220182538553092650666918747933084442045236103759765625)
def q11EdgeS005G013082P00LogP4 : Rat := ((115021488344832376269127760460443281172117844888167252485336869030018506959852507369178401 : Rat) / 744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625)
def q11EdgeS005G013082P00LogP5 : Rat := ((2118232995323941469315103299283326876172520794161008090935773511301374352279952490403546178805676486147844373001 : Rat) / 691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625)
def q11EdgeS005G013082P00LogP6 : Rat := ((39009328491971496682945715818998044427937317034601427514839880226332910742621924796278473347848483110692917020817966126250047644727601 : Rat) / 642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625)
theorem q11EdgeS005G013082P00LogH6_exact : hsum (q11EdgeS005G013082P00LogY ^ 2) 6 0 = q11EdgeS005G013082P00LogH6 := by
  have hBridge1 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge8 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G013082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G013082P00LogH5_exact : hsum (q11EdgeS005G013082P00LogY ^ 2) 5 1 = q11EdgeS005G013082P00LogH5 := by
  have hBridge1 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge8 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18415976230228534554601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 928922298102953720475625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH6)) = q11EdgeS005G013082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 5 0 q11EdgeS005G013082P00LogH6 q11EdgeS005G013082P00LogH5 q11EdgeS005G013082P00LogH6_exact hBridge32
theorem q11EdgeS005G013082P00LogH4_exact : hsum (q11EdgeS005G013082P00LogY ^ 2) 4 2 = q11EdgeS005G013082P00LogH4 := by
  have hBridge1 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge8 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogH4 = N3.frac (10383889065204547736223284) (91963307512192418327086875) := by simp only [q11EdgeS005G013082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10218145279132490925231875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18415976230228534554601 : Int) * (1 : Int) * (10218145279132490925231875 : Int) = (18415976230228534554601 : Int) * 928922298102953720475625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH5) = N3.frac (18415976230228534554601) (10218145279132490925231875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10218145279132490925231875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (91963307512192418327086875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10218145279132490925231875 + (18415976230228534554601 : Int) * 9) * (91963307512192418327086875 : Int) = (10383889065204547736223284 : Int) * 9 * 10218145279132490925231875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH5)) = N3.frac (10383889065204547736223284) (91963307512192418327086875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91963307512192418327086875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (91963307512192418327086875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10383889065204547736223284 : Int) * 91963307512192418327086875 = (10383889065204547736223284 : Int) * 91963307512192418327086875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH5)) = q11EdgeS005G013082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 4 1 q11EdgeS005G013082P00LogH5 q11EdgeS005G013082P00LogH4 q11EdgeS005G013082P00LogH5_exact hBridge32
theorem q11EdgeS005G013082P00LogH3_exact : hsum (q11EdgeS005G013082P00LogY ^ 2) 3 3 = q11EdgeS005G013082P00LogH3 := by
  have hBridge1 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge8 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogH3 = N3.frac (86765373134789367546824175694457816768545473629663) (597987368687620862343393409700865276578719864453125) := by simp only [q11EdgeS005G013082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P00LogH4 = N3.frac (10383889065204547736223284) (91963307512192418327086875) := by simp only [q11EdgeS005G013082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (91963307512192418327086875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (85426766955374408906199058528695039511245694921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18415976230228534554601 : Int) * (10383889065204547736223284 : Int) * (85426766955374408906199058528695039511245694921875 : Int) = (191229454202136948660731023680396751042825529684 : Int) * 928922298102953720475625 * 91963307512192418327086875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH4) = N3.frac (191229454202136948660731023680396751042825529684) (85426766955374408906199058528695039511245694921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85426766955374408906199058528695039511245694921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (597987368687620862343393409700865276578719864453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 85426766955374408906199058528695039511245694921875 + (191229454202136948660731023680396751042825529684 : Int) * 7) * (597987368687620862343393409700865276578719864453125 : Int) = (86765373134789367546824175694457816768545473629663 : Int) * 7 * 85426766955374408906199058528695039511245694921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH4)) = N3.frac (86765373134789367546824175694457816768545473629663) (597987368687620862343393409700865276578719864453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (597987368687620862343393409700865276578719864453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (597987368687620862343393409700865276578719864453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (86765373134789367546824175694457816768545473629663 : Int) * 597987368687620862343393409700865276578719864453125 = (86765373134789367546824175694457816768545473629663 : Int) * 597987368687620862343393409700865276578719864453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH4)) = q11EdgeS005G013082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 3 2 q11EdgeS005G013082P00LogH4 q11EdgeS005G013082P00LogH3 q11EdgeS005G013082P00LogH4_exact hBridge32
theorem q11EdgeS005G013082P00LogH2_exact : hsum (q11EdgeS005G013082P00LogY ^ 2) 2 4 = q11EdgeS005G013082P00LogH2 := by
  have hBridge1 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge8 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogH2 = N3.frac (112694629200825798465620495934287384225786559204582851707302783605630245088) (555483800757843040004586499217293206912174692317627518337348619905517578125) := by simp only [q11EdgeS005G013082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P00LogH3 = N3.frac (86765373134789367546824175694457816768545473629663) (597987368687620862343393409700865276578719864453125) := by simp only [q11EdgeS005G013082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (597987368687620862343393409700865276578719864453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (555483800757843040004586499217293206912174692317627518337348619905517578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18415976230228534554601 : Int) * (86765373134789367546824175694457816768545473629663 : Int) * (555483800757843040004586499217293206912174692317627518337348619905517578125 : Int) = (1597869049257190464703196090828742843351620741057348039833059624526729463 : Int) * 928922298102953720475625 * 597987368687620862343393409700865276578719864453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH3) = N3.frac (1597869049257190464703196090828742843351620741057348039833059624526729463) (555483800757843040004586499217293206912174692317627518337348619905517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (555483800757843040004586499217293206912174692317627518337348619905517578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (555483800757843040004586499217293206912174692317627518337348619905517578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 555483800757843040004586499217293206912174692317627518337348619905517578125 + (1597869049257190464703196090828742843351620741057348039833059624526729463 : Int) * 5) * (555483800757843040004586499217293206912174692317627518337348619905517578125 : Int) = (112694629200825798465620495934287384225786559204582851707302783605630245088 : Int) * 5 * 555483800757843040004586499217293206912174692317627518337348619905517578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH3)) = N3.frac (112694629200825798465620495934287384225786559204582851707302783605630245088) (555483800757843040004586499217293206912174692317627518337348619905517578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (555483800757843040004586499217293206912174692317627518337348619905517578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (555483800757843040004586499217293206912174692317627518337348619905517578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (112694629200825798465620495934287384225786559204582851707302783605630245088 : Int) * 555483800757843040004586499217293206912174692317627518337348619905517578125 = (112694629200825798465620495934287384225786559204582851707302783605630245088 : Int) * 555483800757843040004586499217293206912174692317627518337348619905517578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH3)) = q11EdgeS005G013082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 2 3 q11EdgeS005G013082P00LogH3 q11EdgeS005G013082P00LogH2 q11EdgeS005G013082P00LogH3_exact hBridge32
theorem q11EdgeS005G013082P00LogH1_exact : hsum (q11EdgeS005G013082P00LogY ^ 2) 1 5 = q11EdgeS005G013082P00LogH1 := by
  have hBridge1 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge8 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogH1 = N3.frac (174075811198949767149913027855338145600148960338649018869809108589324309600650059713110804913284263) (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125) := by simp only [q11EdgeS005G013082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P00LogH2 = N3.frac (112694629200825798465620495934287384225786559204582851707302783605630245088) (555483800757843040004586499217293206912174692317627518337348619905517578125) := by simp only [q11EdgeS005G013082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (555483800757843040004586499217293206912174692317627518337348619905517578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18415976230228534554601 : Int) * (112694629200825798465620495934287384225786559204582851707302783605630245088 : Int) * (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 : Int) = (2075381612636826417803973097760378879140401326083458988634014639147051161780042451137080548049888 : Int) * 928922298102953720475625 * 555483800757843040004586499217293206912174692317627518337348619905517578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH2) = N3.frac (2075381612636826417803973097760378879140401326083458988634014639147051161780042451137080548049888) (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 + (2075381612636826417803973097760378879140401326083458988634014639147051161780042451137080548049888 : Int) * 3) * (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 : Int) = (174075811198949767149913027855338145600148960338649018869809108589324309600650059713110804913284263 : Int) * 3 * 516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH2)) = N3.frac (174075811198949767149913027855338145600148960338649018869809108589324309600650059713110804913284263) (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174075811198949767149913027855338145600148960338649018869809108589324309600650059713110804913284263 : Int) * 516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 = (174075811198949767149913027855338145600148960338649018869809108589324309600650059713110804913284263 : Int) * 516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH2)) = q11EdgeS005G013082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 1 4 q11EdgeS005G013082P00LogH2 q11EdgeS005G013082P00LogH1 q11EdgeS005G013082P00LogH2_exact hBridge32
theorem q11EdgeS005G013082P00LogH0_exact : hsum (q11EdgeS005G013082P00LogY ^ 2) 0 6 = q11EdgeS005G013082P00LogH0 := by
  have hBridge1 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge6 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge8 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G013082P00LogH0 = N3.frac (482530878979336880254751677479937458337620111221162656490331339055769316971541615668828114006848015108708647199491606372188) (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125) := by simp only [q11EdgeS005G013082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G013082P00LogH1 = N3.frac (174075811198949767149913027855338145600148960338649018869809108589324309600650059713110804913284263) (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125) := by simp only [q11EdgeS005G013082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18415976230228534554601 : Int) * (174075811198949767149913027855338145600148960338649018869809108589324309600650059713110804913284263 : Int) * (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 : Int) = (3205776001297609050775992920385813203001429347420748412309472376071962786404086366742855592215810030282086511472807544063 : Int) * 928922298102953720475625 * 516001288758938822196327164272733300163025677037696679643525281850531775316610051785921173095703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH1) = N3.frac (3205776001297609050775992920385813203001429347420748412309472376071962786404086366742855592215810030282086511472807544063) (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 + (3205776001297609050775992920385813203001429347420748412309472376071962786404086366742855592215810030282086511472807544063 : Int) * 1) * (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 : Int) = (482530878979336880254751677479937458337620111221162656490331339055769316971541615668828114006848015108708647199491606372188 : Int) * 1 * 479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH1)) = N3.frac (482530878979336880254751677479937458337620111221162656490331339055769316971541615668828114006848015108708647199491606372188) (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (482530878979336880254751677479937458337620111221162656490331339055769316971541615668828114006848015108708647199491606372188 : Int) * 479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 = (482530878979336880254751677479937458337620111221162656490331339055769316971541615668828114006848015108708647199491606372188 : Int) * 479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G013082P00LogY ^ 2) * q11EdgeS005G013082P00LogH1)) = q11EdgeS005G013082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 0 5 q11EdgeS005G013082P00LogH1 q11EdgeS005G013082P00LogH0 q11EdgeS005G013082P00LogH1_exact hBridge32
theorem q11EdgeS005G013082P00LogP0_exact : (q11EdgeS005G013082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P00LogP0 := by
  have hBridge1 : q11EdgeS005G013082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G013082P00LogP1_exact : (q11EdgeS005G013082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P00LogP1 := by
  have hBridge1 : q11EdgeS005G013082P00LogP1 = N3.frac (18415976230228534554601) (928922298102953720475625) := by simp only [q11EdgeS005G013082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge10 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18415976230228534554601 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 1 * 928922298102953720475625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P00LogP0 * (q11EdgeS005G013082P00LogY ^ 2)) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18415976230228534554601 : Int) * 928922298102953720475625 = (18415976230228534554601 : Int) * 928922298102953720475625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P00LogP0 * (q11EdgeS005G013082P00LogY ^ 2)) = q11EdgeS005G013082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 0 q11EdgeS005G013082P00LogP0 q11EdgeS005G013082P00LogP1 q11EdgeS005G013082P00LogP0_exact hBridge19
theorem q11EdgeS005G013082P00LogP2_exact : (q11EdgeS005G013082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P00LogP2 := by
  have hBridge1 : q11EdgeS005G013082P00LogP2 = N3.frac (339148180512342386750583534311106677450269201) (862896635912872817234333924532273126376219140625) := by simp only [q11EdgeS005G013082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P00LogP1 = N3.frac (18415976230228534554601) (928922298102953720475625) := by simp only [q11EdgeS005G013082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge10 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge9.trans hBridge8
  have hInt11 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (862896635912872817234333924532273126376219140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18415976230228534554601 : Int) * (18415976230228534554601 : Int) * (862896635912872817234333924532273126376219140625 : Int) = (339148180512342386750583534311106677450269201 : Int) * 928922298102953720475625 * 928922298102953720475625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P00LogP1 * (q11EdgeS005G013082P00LogY ^ 2)) = N3.frac (339148180512342386750583534311106677450269201) (862896635912872817234333924532273126376219140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862896635912872817234333924532273126376219140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (862896635912872817234333924532273126376219140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (339148180512342386750583534311106677450269201 : Int) * 862896635912872817234333924532273126376219140625 = (339148180512342386750583534311106677450269201 : Int) * 862896635912872817234333924532273126376219140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P00LogP1 * (q11EdgeS005G013082P00LogY ^ 2)) = q11EdgeS005G013082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 1 q11EdgeS005G013082P00LogP1 q11EdgeS005G013082P00LogP2 q11EdgeS005G013082P00LogP1_exact hBridge19
theorem q11EdgeS005G013082P00LogP3_exact : (q11EdgeS005G013082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P00LogP3 := by
  have hBridge1 : q11EdgeS005G013082P00LogP3 = N3.frac (6245744830840553694397341021841987888609067778615586472178083143801) (801563926057493564220182538553092650666918747933084442045236103759765625) := by simp only [q11EdgeS005G013082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P00LogP2 = N3.frac (339148180512342386750583534311106677450269201) (862896635912872817234333924532273126376219140625) := by simp only [q11EdgeS005G013082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge10 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge9.trans hBridge8
  have hInt11 : (862896635912872817234333924532273126376219140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (801563926057493564220182538553092650666918747933084442045236103759765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (339148180512342386750583534311106677450269201 : Int) * (18415976230228534554601 : Int) * (801563926057493564220182538553092650666918747933084442045236103759765625 : Int) = (6245744830840553694397341021841987888609067778615586472178083143801 : Int) * 862896635912872817234333924532273126376219140625 * 928922298102953720475625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P00LogP2 * (q11EdgeS005G013082P00LogY ^ 2)) = N3.frac (6245744830840553694397341021841987888609067778615586472178083143801) (801563926057493564220182538553092650666918747933084442045236103759765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (801563926057493564220182538553092650666918747933084442045236103759765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (801563926057493564220182538553092650666918747933084442045236103759765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6245744830840553694397341021841987888609067778615586472178083143801 : Int) * 801563926057493564220182538553092650666918747933084442045236103759765625 = (6245744830840553694397341021841987888609067778615586472178083143801 : Int) * 801563926057493564220182538553092650666918747933084442045236103759765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P00LogP2 * (q11EdgeS005G013082P00LogY ^ 2)) = q11EdgeS005G013082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 2 q11EdgeS005G013082P00LogP2 q11EdgeS005G013082P00LogP3 q11EdgeS005G013082P00LogP2_exact hBridge19
theorem q11EdgeS005G013082P00LogP4_exact : (q11EdgeS005G013082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P00LogP4 := by
  have hBridge1 : q11EdgeS005G013082P00LogP4 = N3.frac (115021488344832376269127760460443281172117844888167252485336869030018506959852507369178401) (744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625) := by simp only [q11EdgeS005G013082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P00LogP3 = N3.frac (6245744830840553694397341021841987888609067778615586472178083143801) (801563926057493564220182538553092650666918747933084442045236103759765625) := by simp only [q11EdgeS005G013082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge10 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge9.trans hBridge8
  have hInt11 : (801563926057493564220182538553092650666918747933084442045236103759765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6245744830840553694397341021841987888609067778615586472178083143801 : Int) * (18415976230228534554601 : Int) * (744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625 : Int) = (115021488344832376269127760460443281172117844888167252485336869030018506959852507369178401 : Int) * 801563926057493564220182538553092650666918747933084442045236103759765625 * 928922298102953720475625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P00LogP3 * (q11EdgeS005G013082P00LogY ^ 2)) = N3.frac (115021488344832376269127760460443281172117844888167252485336869030018506959852507369178401) (744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (115021488344832376269127760460443281172117844888167252485336869030018506959852507369178401 : Int) * 744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625 = (115021488344832376269127760460443281172117844888167252485336869030018506959852507369178401 : Int) * 744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P00LogP3 * (q11EdgeS005G013082P00LogY ^ 2)) = q11EdgeS005G013082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 3 q11EdgeS005G013082P00LogP3 q11EdgeS005G013082P00LogP4 q11EdgeS005G013082P00LogP3_exact hBridge19
theorem q11EdgeS005G013082P00LogP5_exact : (q11EdgeS005G013082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P00LogP5 := by
  have hBridge1 : q11EdgeS005G013082P00LogP5 = N3.frac (2118232995323941469315103299283326876172520794161008090935773511301374352279952490403546178805676486147844373001) (691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625) := by simp only [q11EdgeS005G013082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P00LogP4 = N3.frac (115021488344832376269127760460443281172117844888167252485336869030018506959852507369178401) (744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625) := by simp only [q11EdgeS005G013082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge10 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge9.trans hBridge8
  have hInt11 : (744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (115021488344832376269127760460443281172117844888167252485336869030018506959852507369178401 : Int) * (18415976230228534554601 : Int) * (691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625 : Int) = (2118232995323941469315103299283326876172520794161008090935773511301374352279952490403546178805676486147844373001 : Int) * 744590604269752990182290280335834487969734021699418008143615125325442677224545529272613525390625 * 928922298102953720475625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P00LogP4 * (q11EdgeS005G013082P00LogY ^ 2)) = N3.frac (2118232995323941469315103299283326876172520794161008090935773511301374352279952490403546178805676486147844373001) (691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2118232995323941469315103299283326876172520794161008090935773511301374352279952490403546178805676486147844373001 : Int) * 691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625 = (2118232995323941469315103299283326876172520794161008090935773511301374352279952490403546178805676486147844373001 : Int) * 691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P00LogP4 * (q11EdgeS005G013082P00LogY ^ 2)) = q11EdgeS005G013082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 4 q11EdgeS005G013082P00LogP4 q11EdgeS005G013082P00LogP5 q11EdgeS005G013082P00LogP4_exact hBridge19
theorem q11EdgeS005G013082P00LogP6_exact : (q11EdgeS005G013082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P00LogP6 := by
  have hBridge1 : q11EdgeS005G013082P00LogP6 = N3.frac (39009328491971496682945715818998044427937317034601427514839880226332910742621924796278473347848483110692917020817966126250047644727601) (642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625) := by simp only [q11EdgeS005G013082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G013082P00LogP5 = N3.frac (2118232995323941469315103299283326876172520794161008090935773511301374352279952490403546178805676486147844373001) (691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625) := by simp only [q11EdgeS005G013082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge8 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge10 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge9.trans hBridge8
  have hInt11 : (691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2118232995323941469315103299283326876172520794161008090935773511301374352279952490403546178805676486147844373001 : Int) * (18415976230228534554601 : Int) * (642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625 : Int) = (39009328491971496682945715818998044427937317034601427514839880226332910742621924796278473347848483110692917020817966126250047644727601 : Int) * 691666815264125932473269386088819112748367506311315884672470226089029371118524573307482335374649646577816104888916015625 * 928922298102953720475625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G013082P00LogP5 * (q11EdgeS005G013082P00LogY ^ 2)) = N3.frac (39009328491971496682945715818998044427937317034601427514839880226332910742621924796278473347848483110692917020817966126250047644727601) (642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39009328491971496682945715818998044427937317034601427514839880226332910742621924796278473347848483110692917020817966126250047644727601 : Int) * 642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625 = (39009328491971496682945715818998044427937317034601427514839880226332910742621924796278473347848483110692917020817966126250047644727601 : Int) * 642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G013082P00LogP5 * (q11EdgeS005G013082P00LogY ^ 2)) = q11EdgeS005G013082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00LogY ^ 2) 5 q11EdgeS005G013082P00LogP5 q11EdgeS005G013082P00LogP6 q11EdgeS005G013082P00LogP5_exact hBridge19
def q11EdgeS005G013082P00LogPositive : QI := ⟨((225213258673 : Rat) / 549755813888), ((450426517387 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P00LogPositive_exact : logPos q11EdgeS005G013082P00LogArgument q11EdgeS005G013082P00LogK = q11EdgeS005G013082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G013082P00LogArgument q11EdgeS005G013082P00LogK q11EdgeS005G013082P00LogDown q11EdgeS005G013082P00LogUp q11EdgeS005G013082P00LogY q11EdgeS005G013082P00LogH0 q11EdgeS005G013082P00LogP6 q11EdgeS005G013082P00LogPositive
    q11EdgeS005G013082P00LogDown_exact q11EdgeS005G013082P00LogUp_exact q11EdgeS005G013082P00LogY_exact q11EdgeS005G013082P00LogH0_exact q11EdgeS005G013082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P00LogDown = N3.frac (414050337837) (549755813888) := by simp only [q11EdgeS005G013082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P00LogUp = N3.frac (828100675675) (1099511627776) := by simp only [q11EdgeS005G013082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P00LogY = N3.frac (-135705476051) (963806151725) := by simp only [q11EdgeS005G013082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G013082P00LogH0 = N3.frac (482530878979336880254751677479937458337620111221162656490331339055769316971541615668828114006848015108708647199491606372188) (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125) := by simp only [q11EdgeS005G013082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P00LogP6 = N3.frac (39009328491971496682945715818998044427937317034601427514839880226332910742621924796278473347848483110692917020817966126250047644727601) (642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625) := by simp only [q11EdgeS005G013082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (414050337837 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G013082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963806151725 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-135705476051 : Int) * 1 < (0 : Int) * 963806151725 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G013082P00LogY) = N3.frac (135705476051) (963806151725) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-135705476051) (963806151725))
  have hInt18 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-135705476051 : Int) * (482530878979336880254751677479937458337620111221162656490331339055769316971541615668828114006848015108708647199491606372188 : Int) * (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 : Int) = (-65482082641198380327272258547205728785413716275659445244724199245287463997662168573695999972591810964331747484067216407916477626469588 : Int) * 963806151725 * 479325102978039271203975684559551645134618681873741908078021866679697354185137529302085258414632205078426560688018798828125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0) = N3.frac (-65482082641198380327272258547205728785413716275659445244724199245287463997662168573695999972591810964331747484067216407916477626469588) (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-65482082641198380327272258547205728785413716275659445244724199245287463997662168573695999972591810964331747484067216407916477626469588 : Int) * (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 : Int) = (-130964165282396760654544517094411457570827432551318890489448398490574927995324337147391999945183621928663494968134432815832955252939176 : Int) * 1 * 461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) = N3.frac (-130964165282396760654544517094411457570827432551318890489448398490574927995324337147391999945183621928663494968134432815832955252939176) (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (619250008931545489908077105466002061329551221195173774185726372191069726752118088984945527945426498244511633837391949951714698347904599769413471221923828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (135705476051 : Int) * (39009328491971496682945715818998044427937317034601427514839880226332910742621924796278473347848483110692917020817966126250047644727601 : Int) * (619250008931545489908077105466002061329551221195173774185726372191069726752118088984945527945426498244511633837391949951714698347904599769413471221923828125 : Int) = (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651 : Int) * 963806151725 * 642504727556703010115430798005266862813093569534275504196669763366642125021364953235763211942292501084431832549260075591176781713962554931640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) = N3.frac (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651) (619250008931545489908077105466002061329551221195173774185726372191069726752118088984945527945426498244511633837391949951714698347904599769413471221923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (963806151725 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-135705476051 : Int) * (-135705476051 : Int) * (928922298102953720475625 : Int) = (18415976230228534554601 : Int) * 963806151725 * 963806151725 := by decide +kernel
  have hBridge37 : (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) = N3.frac (18415976230228534554601) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G013082P00LogY ^ 2) = (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogY) := pow_two q11EdgeS005G013082P00LogY
  have hBridge39 : (q11EdgeS005G013082P00LogY ^ 2) = N3.frac (18415976230228534554601) (928922298102953720475625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 928922298102953720475625 - (18415976230228534554601 : Int) * 1) * (928922298102953720475625 : Int) = (910506321872725185921024 : Int) * 1 * 928922298102953720475625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2)) = N3.frac (910506321872725185921024) (928922298102953720475625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (619250008931545489908077105466002061329551221195173774185726372191069726752118088984945527945426498244511633837391949951714698347904599769413471221923828125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (928922298102953720475625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (606973316394030131123551361152836200128955164405096218858342535158137847350662585844882709527401094069647366131181686610575816932720640000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (910506321872725185921024 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651 : Int) * 928922298102953720475625 * (606973316394030131123551361152836200128955164405096218858342535158137847350662585844882709527401094069647366131181686610575816932720640000000000000000000000 : Int) = (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651 : Int) * 619250008931545489908077105466002061329551221195173774185726372191069726752118088984945527945426498244511633837391949951714698347904599769413471221923828125 * (910506321872725185921024 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))) = N3.frac (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651) (606973316394030131123551361152836200128955164405096218858342535158137847350662585844882709527401094069647366131181686610575816932720640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (606973316394030131123551361152836200128955164405096218858342535158137847350662585844882709527401094069647366131181686610575816932720640000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651 : Int) * (303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000 : Int) = (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651 : Int) * 1 * 606973316394030131123551361152836200128955164405096218858342535158137847350662585844882709527401094069647366131181686610575816932720640000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2)))) = N3.frac (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651) (303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G013082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G013082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G013082P00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G013082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((828100675675 : Int) * 549755813888 - (414050337837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G013082P00LogUp - q11EdgeS005G013082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (828100675674 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (414050337837 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (828100675674 : Int) = (1 : Int) * 1099511627776 * (414050337837 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P00LogUp - q11EdgeS005G013082P00LogDown) / q11EdgeS005G013082P00LogDown) = N3.frac (1) (828100675674) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-130964165282396760654544517094411457570827432551318890489448398490574927995324337147391999945183621928663494968134432815832955252939176 : Int) * 303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000 - (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651 : Int) * 461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625) * (4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 : Int) = (-1324930004841598938653957910744856413541168974534433365672370867671381552174322381778595718911400027719391161788781941951570423239211515263121220676994779739 : Int) * 461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 * 303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) = N3.frac (-1324930004841598938653957910744856413541168974534433365672370867671381552174322381778595718911400027719391161788781941951570423239211515263121220676994779739) (4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G013082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1324930004841598938653957910744856413541168974534433365672370867671381552174322381778595718911400027719391161788781941951570423239211515263121220676994779739 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000) * (4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 : Int) = (1914628185747441502077712364100373262672794146624161339870849973666500522806917759841893791191876353895381296840726238298323187572469080920461330423456675237 : Int) * 4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) + ((q11EdgeS005G013082P00LogK : Rat) * L2.lo)) = N3.frac (1914628185747441502077712364100373262672794146624161339870849973666500522806917759841893791191876353895381296840726238298323187572469080920461330423456675237) (4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (7789490893723386682752242468128064568321591276532068142015395867862769041000169851675994772268314040560474532016831644835722983969914880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-130964165282396760654544517094411457570827432551318890489448398490574927995324337147391999945183621928663494968134432815832955252939176 : Int) * 303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000 + (5293779493432829888882115778208090968931281572168298359945515813154329278336000240388891418833294117154815632783942770576355083089190413924183651 : Int) * 461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625) * (7789490893723386682752242468128064568321591276532068142015395867862769041000169851675994772268314040560474532016831644835722983969914880000000000000000000000 : Int) = (-2208216674464250883760377916945478745953932954485583155415978796975099441881948400009744852512370286698876171634022700769708309842432964506623593213549872147 : Int) * 461976482926453367165027412055813972688589651352023200750536946374960110124841725306517217930458840007889305274746566812992095947265625 * 303486658197015065561775680576418100064477582202548109429171267579068923675331292922441354763700547034823683065590843305287908466360320000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) = N3.frac (-2208216674464250883760377916945478745953932954485583155415978796975099441881948400009744852512370286698876171634022700769708309842432964506623593213549872147) (7789490893723386682752242468128064568321591276532068142015395867862769041000169851675994772268314040560474532016831644835722983969914880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7789490893723386682752242468128064568321591276532068142015395867862769041000169851675994772268314040560474532016831644835722983969914880000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (828100675674 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2208216674464250883760377916945478745953932954485583155415978796975099441881948400009744852512370286698876171634022700769708309842432964506623593213549872147 : Int) * 828100675674 + (1 : Int) * 7789490893723386682752242468128064568321591276532068142015395867862769041000169851675994772268314040560474532016831644835722983969914880000000000000000000000) * (23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 : Int) = (-6624650023364533289351317294512982044514623935252556332097949093778179408822802932633099393983436804606179085282754595491088352828275533519870779640649616441 : Int) * 7789490893723386682752242468128064568321591276532068142015395867862769041000169851675994772268314040560474532016831644835722983969914880000000000000000000000 * 828100675674 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) + ((q11EdgeS005G013082P00LogUp - q11EdgeS005G013082P00LogDown) / q11EdgeS005G013082P00LogDown)) = N3.frac (-6624650023364533289351317294512982044514623935252556332097949093778179408822802932633099393983436804606179085282754595491088352828275533519870779640649616441) (23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G013082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6624650023364533289351317294512982044514623935252556332097949093778179408822802932633099393983436804606179085282754595491088352828275533519870779640649616441 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000) * (23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 : Int) = (9573140929580668914330402552394336496603448397944801389323119886740827170509443963072936463655945613022711192181591247880061124826177942332549144813517403079 : Int) * 23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) + ((q11EdgeS005G013082P00LogUp - q11EdgeS005G013082P00LogDown) / q11EdgeS005G013082P00LogDown)) + ((q11EdgeS005G013082P00LogK : Rat) * L2.hi)) = N3.frac (9573140929580668914330402552394336496603448397944801389323119886740827170509443963072936463655945613022711192181591247880061124826177942332549144813517403079) (23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (450426517346 : Int) * 4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 ≤ (1914628185747441502077712364100373262672794146624161339870849973666500522806917759841893791191876353895381296840726238298323187572469080920461330423456675237 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1914628185747441502077712364100373262672794146624161339870849973666500522806917759841893791191876353895381296840726238298323187572469080920461330423456675237 : Int) * 1099511627776 < ((450426517346 : Int)+1) * 4673694536234032009651345480876838740992954765919240885209237520717661424600101911005596863360988424336284719210098986901433790381948928000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) + ((q11EdgeS005G013082P00LogK : Rat) * L2.lo))) = N3.frac (450426517346) 1099511627776 := root129_rdn_cert (450426517346 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((450426517387 : Int)-1) * 23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 < (9573140929580668914330402552394336496603448397944801389323119886740827170509443963072936463655945613022711192181591247880061124826177942332549144813517403079 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (9573140929580668914330402552394336496603448397944801389323119886740827170509443963072936463655945613022711192181591247880061124826177942332549144813517403079 : Int) * 1099511627776 ≤ (450426517387 : Int) * 23368472681170160048256727404384193704964773829596204426046187603588307123000509555027984316804942121681423596050494934507168951909744640000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) + ((q11EdgeS005G013082P00LogUp - q11EdgeS005G013082P00LogDown) / q11EdgeS005G013082P00LogDown)) + ((q11EdgeS005G013082P00LogK : Rat) * L2.hi))) = N3.frac (450426517387) 1099511627776 := root129_rup_cert (450426517387 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G013082P00LogPositive.lo = N3.frac (225213258673) (549755813888) := by simp only [q11EdgeS005G013082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G013082P00LogPositive.hi = N3.frac (450426517387) (1099511627776) := by simp only [q11EdgeS005G013082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (450426517346 : Int) * 549755813888 = (225213258673 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) + ((q11EdgeS005G013082P00LogK : Rat) * L2.lo))) = q11EdgeS005G013082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (450426517387 : Int) * 1099511627776 = (450426517387 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G013082P00LogY * q11EdgeS005G013082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G013082P00LogY) * q11EdgeS005G013082P00LogP6) / ((1 : Rat) - (q11EdgeS005G013082P00LogY ^ 2))))) + ((q11EdgeS005G013082P00LogUp - q11EdgeS005G013082P00LogDown) / q11EdgeS005G013082P00LogDown)) + ((q11EdgeS005G013082P00LogK : Rat) * L2.hi))) = q11EdgeS005G013082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G013082P00LogValue : QI := ⟨((225213258673 : Rat) / 549755813888), ((450426517387 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G013082P00LogValue_exact : logI q11EdgeS005G013082P00LogArgument = q11EdgeS005G013082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G013082P00LogArgument q11EdgeS005G013082P00LogK q11EdgeS005G013082P00LogPositive q11EdgeS005G013082P00LogValue q11EdgeS005G013082P00LogK_exact q11EdgeS005G013082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P00LogArgument = N3.frac (68391968040016807078001572842161294441761) (45403757245594933818098316484944025000000) := by simp only [q11EdgeS005G013082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (45403757245594933818098316484944025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 45403757245594933818098316484944025000000 < (68391968040016807078001572842161294441761 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G013082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P00LogPositive.lo = N3.frac (225213258673) (549755813888) := by simp only [q11EdgeS005G013082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G013082P00LogPositive.hi = N3.frac (450426517387) (1099511627776) := by simp only [q11EdgeS005G013082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G013082P00LogValue.lo = N3.frac (225213258673) (549755813888) := by simp only [q11EdgeS005G013082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G013082P00LogValue.hi = N3.frac (450426517387) (1099511627776) := by simp only [q11EdgeS005G013082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (225213258673 : Int) * 549755813888 = (225213258673 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G013082P00LogPositive.lo = q11EdgeS005G013082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (450426517387 : Int) * 1099511627776 = (450426517387 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G013082P00LogPositive.hi = q11EdgeS005G013082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G013082P00AtanMagnitude : Rat := ((114459129022021288431 : Rat) / 235140544831250000000)
def q11EdgeS005G013082P00AtanReduced : Rat := ((114459129022021288431 : Rat) / 235140544831250000000)
def q11EdgeS005G013082P00AtanRatio : Rat := ((-6222286787207423138 : Rat) / 584740218684521288431)
def q11EdgeS005G013082P00AtanDown : Rat := ((-1462503445 : Rat) / 137438953472)
def q11EdgeS005G013082P00AtanUp : Rat := ((-11700027559 : Rat) / 1099511627776)
def q11EdgeS005G013082P00AtanIndex : Nat := 2
theorem q11EdgeS005G013082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G013082P00AtanArgument = q11EdgeS005G013082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G013082P00AtanArgument = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 235140544831250000000 ≤ (114459129022021288431 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G013082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P00AtanMagnitude = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (114459129022021288431 : Int) * 235140544831250000000 = (114459129022021288431 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P00AtanArgument = q11EdgeS005G013082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G013082P00AtanMagnitude = q11EdgeS005G013082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G013082P00AtanMagnitude = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (114459129022021288431 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G013082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G013082P00AtanReduced = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (114459129022021288431 : Int) * 235140544831250000000 = (114459129022021288431 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P00AtanMagnitude = q11EdgeS005G013082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G013082P00AtanIndex_exact : atIdx q11EdgeS005G013082P00AtanReduced = q11EdgeS005G013082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G013082P00AtanReduced = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 235140544831250000000 ≤ (114459129022021288431 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 235140544831250000000 ≤ (114459129022021288431 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G013082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (114459129022021288431 : Int) * 8 < (5 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G013082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G013082P00AtanIndex]
theorem q11EdgeS005G013082P00AtanRatio_exact : (q11EdgeS005G013082P00AtanReduced - (q11EdgeS005G013082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G013082P00AtanReduced * ((q11EdgeS005G013082P00AtanIndex : Rat) / 4)) = q11EdgeS005G013082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G013082P00AtanReduced = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G013082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G013082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G013082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G013082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((114459129022021288431 : Int) * 2 - (1 : Int) * 235140544831250000000) * (235140544831250000000 : Int) = (-3111143393603711569 : Int) * 235140544831250000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G013082P00AtanReduced - ((q11EdgeS005G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3111143393603711569) (235140544831250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (114459129022021288431 : Int) * (1 : Int) * (470281089662500000000 : Int) = (114459129022021288431 : Int) * 235140544831250000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G013082P00AtanReduced * ((q11EdgeS005G013082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (114459129022021288431) (470281089662500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 470281089662500000000 + (114459129022021288431 : Int) * 1) * (470281089662500000000 : Int) = (584740218684521288431 : Int) * 1 * 470281089662500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G013082P00AtanReduced * ((q11EdgeS005G013082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (584740218684521288431) (470281089662500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235140544831250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (470281089662500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (584740218684521288431 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (584740218684521288431 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-3111143393603711569 : Int) * 470281089662500000000 * (584740218684521288431 : Int) = (-6222286787207423138 : Int) * 235140544831250000000 * (584740218684521288431 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G013082P00AtanReduced - ((q11EdgeS005G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P00AtanReduced * ((q11EdgeS005G013082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6222286787207423138) (584740218684521288431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G013082P00AtanRatio = N3.frac (-6222286787207423138) (584740218684521288431) := by simp only [q11EdgeS005G013082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (584740218684521288431 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (584740218684521288431 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-6222286787207423138 : Int) * 584740218684521288431 = (-6222286787207423138 : Int) * 584740218684521288431 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G013082P00AtanReduced - ((q11EdgeS005G013082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G013082P00AtanReduced * ((q11EdgeS005G013082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G013082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G013082P00AtanDown_exact : rdn q11EdgeS005G013082P00AtanRatio = q11EdgeS005G013082P00AtanDown := by
  have hBridge1 : q11EdgeS005G013082P00AtanRatio = N3.frac (-6222286787207423138) (584740218684521288431) := by simp only [q11EdgeS005G013082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (584740218684521288431 : Nat) := by decide +kernel
  have hInt3 : (-11700027560 : Int) * 584740218684521288431 ≤ (-6222286787207423138 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6222286787207423138 : Int) * 1099511627776 < ((-11700027560 : Int)+1) * 584740218684521288431 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G013082P00AtanRatio) = N3.frac (-11700027560) 1099511627776 := root129_rdn_cert (-11700027560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11700027560 : Int) * 137438953472 = (-1462503445 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G013082P00AtanRatio) = q11EdgeS005G013082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G013082P00AtanUp_exact : rup q11EdgeS005G013082P00AtanRatio = q11EdgeS005G013082P00AtanUp := by
  have hBridge1 : q11EdgeS005G013082P00AtanRatio = N3.frac (-6222286787207423138) (584740218684521288431) := by simp only [q11EdgeS005G013082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (584740218684521288431 : Nat) := by decide +kernel
  have hInt3 : ((-11700027559 : Int)-1) * 584740218684521288431 < (-6222286787207423138 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6222286787207423138 : Int) * 1099511627776 ≤ (-11700027559 : Int) * 584740218684521288431 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G013082P00AtanRatio) = N3.frac (-11700027559) 1099511627776 := root129_rup_cert (-11700027559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G013082P00AtanUp = N3.frac (-11700027559) (1099511627776) := by simp only [q11EdgeS005G013082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-11700027559 : Int) * 1099511627776 = (-11700027559 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G013082P00AtanRatio) = q11EdgeS005G013082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G013082P00AtanH0 : Rat := ((1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057 : Rat) / (693 * 2 ^ 370))
def q11EdgeS005G013082P00AtanH1 : Rat := ((29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431 : Rat) / (693 * 2 ^ 296))
def q11EdgeS005G013082P00AtanH2 : Rat := ((4670433013882159936214896913989941389504168315881973369386619847326797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G013082P00AtanH3 : Rat := ((35321269652689842991309680151784232316782335119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G013082P00AtanH4 : Rat := ((207764874999324657590399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G013082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G013082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G013082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G013082P00AtanP1 : Rat := ((2138916326636868025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G013082P00AtanP2 : Rat := ((4574963052353753108765353181267400625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G013082P00AtanP3 : Rat := ((9785463166439882935311973966285881237376340182927515625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G013082P00AtanP4 : Rat := ((20930286930401969508388397546019184580681241192425915598961779344250390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G013082P00AtanP5 : Rat := ((44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G013082P00AtanP6 : Rat := ((95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G013082P00AtanH6_exact : hsum (-q11EdgeS005G013082P00AtanDown ^ 2) 6 0 = q11EdgeS005G013082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge8 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (-2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G013082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G013082P00AtanH5_exact : hsum (-q11EdgeS005G013082P00AtanDown ^ 2) 5 1 = q11EdgeS005G013082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge8 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (-2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G013082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2138916326636868025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH6)) = q11EdgeS005G013082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P00AtanDown ^ 2) 5 0 q11EdgeS005G013082P00AtanH6 q11EdgeS005G013082P00AtanH5 q11EdgeS005G013082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b583fb9878005ba9 : q11EdgeS005G013082P00AtanH4 = N3.frac (207764874999324657590399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanH4_exact : hsum (-q11EdgeS005G013082P00AtanDown ^ 2) 4 2 = q11EdgeS005G013082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge8 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (-2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P00AtanH4 = N3.frac (207764874999324657590399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b583fb9878005ba9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G013082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2138916326636868025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-2138916326636868025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH5) = N3.frac (-2138916326636868025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-2138916326636868025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207764874999324657590399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH5)) = N3.frac (207764874999324657590399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207764874999324657590399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207764874999324657590399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH5)) = q11EdgeS005G013082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P00AtanDown ^ 2) 4 1 q11EdgeS005G013082P00AtanH5 q11EdgeS005G013082P00AtanH4 q11EdgeS005G013082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f361b6158095d82 : q11EdgeS005G013082P00AtanH3 = N3.frac (35321269652689842991309680151784232316782335119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanH3_exact : hsum (-q11EdgeS005G013082P00AtanDown ^ 2) 3 3 = q11EdgeS005G013082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge8 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (-2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P00AtanH3 = N3.frac (35321269652689842991309680151784232316782335119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9f361b6158095d82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P00AtanH4 = N3.frac (207764874999324657590399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b583fb9878005ba9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2138916326636868025 : Int) * (207764874999324657590399 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-444391683237723554699656012967472670091975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH4) = N3.frac (-444391683237723554699656012967472670091975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-444391683237723554699656012967472670091975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35321269652689842991309680151784232316782335119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH4)) = N3.frac (35321269652689842991309680151784232316782335119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35321269652689842991309680151784232316782335119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35321269652689842991309680151784232316782335119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH4)) = q11EdgeS005G013082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P00AtanDown ^ 2) 3 2 q11EdgeS005G013082P00AtanH4 q11EdgeS005G013082P00AtanH3 q11EdgeS005G013082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eee775a1d77b60c8 : q11EdgeS005G013082P00AtanH2 = N3.frac (4670433013882159936214896913989941389504168315881973369386619847326797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanH2_exact : hsum (-q11EdgeS005G013082P00AtanDown ^ 2) 2 4 = q11EdgeS005G013082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge8 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (-2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P00AtanH2 = N3.frac (4670433013882159936214896913989941389504168315881973369386619847326797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_eee775a1d77b60c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P00AtanH3 = N3.frac (35321269652689842991309680151784232316782335119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9f361b6158095d82
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2138916326636868025 : Int) * (35321269652689842991309680151784232316782335119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-75549240337681642232689967241924940693391064636162592916125669975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH3) = N3.frac (-75549240337681642232689967241924940693391064636162592916125669975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-75549240337681642232689967241924940693391064636162592916125669975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4670433013882159936214896913989941389504168315881973369386619847326797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH3)) = N3.frac (4670433013882159936214896913989941389504168315881973369386619847326797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4670433013882159936214896913989941389504168315881973369386619847326797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4670433013882159936214896913989941389504168315881973369386619847326797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH3)) = q11EdgeS005G013082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P00AtanDown ^ 2) 2 3 q11EdgeS005G013082P00AtanH3 q11EdgeS005G013082P00AtanH2 q11EdgeS005G013082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ee5d01bcbfc53783 : q11EdgeS005G013082P00AtanH1 = N3.frac (29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanH1_exact : hsum (-q11EdgeS005G013082P00AtanDown ^ 2) 1 5 = q11EdgeS005G013082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge8 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (-2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P00AtanH1 = N3.frac (29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ee5d01bcbfc53783
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P00AtanH2 = N3.frac (4670433013882159936214896913989941389504168315881973369386619847326797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_eee775a1d77b60c8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2138916326636868025 : Int) * (4670433013882159936214896913989941389504168315881973369386619847326797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-1997933085171277195431818087010282162196991899698230666696319662053353120836128146993185 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH2) = N3.frac (-1997933085171277195431818087010282162196991899698230666696319662053353120836128146993185) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-1997933085171277195431818087010282162196991899698230666696319662053353120836128146993185 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH2)) = N3.frac (29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH2)) = q11EdgeS005G013082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P00AtanDown ^ 2) 1 4 q11EdgeS005G013082P00AtanH2 q11EdgeS005G013082P00AtanH1 q11EdgeS005G013082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54dace08a29cd9fe : q11EdgeS005G013082P00AtanH0 = N3.frac (1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanH0_exact : hsum (-q11EdgeS005G013082P00AtanDown ^ 2) 0 6 = q11EdgeS005G013082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge8 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (-2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G013082P00AtanH0 = N3.frac (1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_54dace08a29cd9fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G013082P00AtanH1 = N3.frac (29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ee5d01bcbfc53783
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2138916326636868025 : Int) * (29407708975243971593305252808323386918018377941652256387892581417891826662212337567375806431 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-62900628856134890208839239615064660544726951135227487876204868891563838789532523411488750909849626780493268775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH1) = N3.frac (-62900628856134890208839239615064660544726951135227487876204868891563838789532523411488750909849626780493268775) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-62900628856134890208839239615064660544726951135227487876204868891563838789532523411488750909849626780493268775 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH1)) = N3.frac (1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G013082P00AtanDown ^ 2)) * q11EdgeS005G013082P00AtanH1)) = q11EdgeS005G013082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G013082P00AtanDown ^ 2) 0 5 q11EdgeS005G013082P00AtanH1 q11EdgeS005G013082P00AtanH0 q11EdgeS005G013082P00AtanH1_exact hBridge33
theorem q11EdgeS005G013082P00AtanP0_exact : (q11EdgeS005G013082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G013082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G013082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G013082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e5dc424d478c036d : q11EdgeS005G013082P00AtanP1 = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanP1_exact : (q11EdgeS005G013082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G013082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G013082P00AtanP1 = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e5dc424d478c036d
  have hBridge2 : q11EdgeS005G013082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G013082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge10 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2138916326636868025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P00AtanP0 * (q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2138916326636868025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (2138916326636868025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P00AtanP0 * (q11EdgeS005G013082P00AtanDown ^ 2)) = q11EdgeS005G013082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00AtanDown ^ 2) 0 q11EdgeS005G013082P00AtanP0 q11EdgeS005G013082P00AtanP1 q11EdgeS005G013082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5795814d28ef4073 : q11EdgeS005G013082P00AtanP2 = N3.frac (4574963052353753108765353181267400625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanP2_exact : (q11EdgeS005G013082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G013082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G013082P00AtanP2 = N3.frac (4574963052353753108765353181267400625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5795814d28ef4073
  have hBridge2 : q11EdgeS005G013082P00AtanP1 = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e5dc424d478c036d
  have hBridge3 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge10 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2138916326636868025 : Int) * (2138916326636868025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4574963052353753108765353181267400625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P00AtanP1 * (q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (4574963052353753108765353181267400625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4574963052353753108765353181267400625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4574963052353753108765353181267400625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P00AtanP1 * (q11EdgeS005G013082P00AtanDown ^ 2)) = q11EdgeS005G013082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00AtanDown ^ 2) 1 q11EdgeS005G013082P00AtanP1 q11EdgeS005G013082P00AtanP2 q11EdgeS005G013082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f2316d8acd6f12d6 : q11EdgeS005G013082P00AtanP3 = N3.frac (9785463166439882935311973966285881237376340182927515625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanP3_exact : (q11EdgeS005G013082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G013082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G013082P00AtanP3 = N3.frac (9785463166439882935311973966285881237376340182927515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f2316d8acd6f12d6
  have hBridge2 : q11EdgeS005G013082P00AtanP2 = N3.frac (4574963052353753108765353181267400625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5795814d28ef4073
  have hBridge3 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge10 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4574963052353753108765353181267400625 : Int) * (2138916326636868025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (9785463166439882935311973966285881237376340182927515625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P00AtanP2 * (q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (9785463166439882935311973966285881237376340182927515625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9785463166439882935311973966285881237376340182927515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (9785463166439882935311973966285881237376340182927515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P00AtanP2 * (q11EdgeS005G013082P00AtanDown ^ 2)) = q11EdgeS005G013082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00AtanDown ^ 2) 2 q11EdgeS005G013082P00AtanP2 q11EdgeS005G013082P00AtanP3 q11EdgeS005G013082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3f554d348c2fc3cc : q11EdgeS005G013082P00AtanP4 = N3.frac (20930286930401969508388397546019184580681241192425915598961779344250390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanP4_exact : (q11EdgeS005G013082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G013082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G013082P00AtanP4 = N3.frac (20930286930401969508388397546019184580681241192425915598961779344250390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3f554d348c2fc3cc
  have hBridge2 : q11EdgeS005G013082P00AtanP3 = N3.frac (9785463166439882935311973966285881237376340182927515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f2316d8acd6f12d6
  have hBridge3 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge10 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9785463166439882935311973966285881237376340182927515625 : Int) * (2138916326636868025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (20930286930401969508388397546019184580681241192425915598961779344250390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P00AtanP3 * (q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (20930286930401969508388397546019184580681241192425915598961779344250390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20930286930401969508388397546019184580681241192425915598961779344250390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (20930286930401969508388397546019184580681241192425915598961779344250390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P00AtanP3 * (q11EdgeS005G013082P00AtanDown ^ 2)) = q11EdgeS005G013082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00AtanDown ^ 2) 3 q11EdgeS005G013082P00AtanP3 q11EdgeS005G013082P00AtanP4 q11EdgeS005G013082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d9f93249877dd89 : q11EdgeS005G013082P00AtanP5 = N3.frac (44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanP5_exact : (q11EdgeS005G013082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G013082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G013082P00AtanP5 = N3.frac (44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3d9f93249877dd89
  have hBridge2 : q11EdgeS005G013082P00AtanP4 = N3.frac (20930286930401969508388397546019184580681241192425915598961779344250390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3f554d348c2fc3cc
  have hBridge3 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge10 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20930286930401969508388397546019184580681241192425915598961779344250390625 : Int) * (2138916326636868025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P00AtanP4 * (q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P00AtanP4 * (q11EdgeS005G013082P00AtanDown ^ 2)) = q11EdgeS005G013082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00AtanDown ^ 2) 4 q11EdgeS005G013082P00AtanP4 q11EdgeS005G013082P00AtanP5 q11EdgeS005G013082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a3ea4c91bc291d80 : q11EdgeS005G013082P00AtanP6 = N3.frac (95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanP6_exact : (q11EdgeS005G013082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G013082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G013082P00AtanP6 = N3.frac (95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a3ea4c91bc291d80
  have hBridge2 : q11EdgeS005G013082P00AtanP5 = N3.frac (44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3d9f93249877dd89
  have hBridge3 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1462503445 : Int) * (-1462503445 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (2138916326636868025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G013082P00AtanDown ^ 2) = (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanDown) := pow_two q11EdgeS005G013082P00AtanDown
  have hBridge10 : (q11EdgeS005G013082P00AtanDown ^ 2) = N3.frac (2138916326636868025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44768132436631028824094552237076309886874655684432413652886356315754215201148385132822265625 : Int) * (2138916326636868025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G013082P00AtanP5 * (q11EdgeS005G013082P00AtanDown ^ 2)) = N3.frac (95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G013082P00AtanP5 * (q11EdgeS005G013082P00AtanDown ^ 2)) = q11EdgeS005G013082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G013082P00AtanDown ^ 2) 5 q11EdgeS005G013082P00AtanP5 q11EdgeS005G013082P00AtanP6 q11EdgeS005G013082P00AtanP5_exact hBridge19
def q11EdgeS005G013082P00AtanSeries : QI := ⟨((-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285 : Rat) / (693 * 2 ^ 481)), ((-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499 : Rat) / (693 * 2 ^ 481))⟩
def q11EdgeS005G013082P00AtanShifted : QI := ⟨((934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Rat) / (330448150634765625 * 2 ^ 481)), ((186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Rat) / (66089630126953125 * 2 ^ 481))⟩
def q11EdgeS005G013082P00AtanPositive : QI := ⟨((934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Rat) / (330448150634765625 * 2 ^ 481)), ((186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Rat) / (66089630126953125 * 2 ^ 481))⟩
def q11EdgeS005G013082P00AtanValue : QI := ⟨((498086351307 : Rat) / 1099511627776), ((498086351309 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bd72ab312cfb3f46 : q11EdgeS005G013082P00AtanSeries.lo = N3.frac (-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285) (((693 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fd5670553aaf729 : q11EdgeS005G013082P00AtanSeries.hi = N3.frac (-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499) (((693 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanSeries_exact : atser q11EdgeS005G013082P00AtanRatio = q11EdgeS005G013082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G013082P00AtanRatio q11EdgeS005G013082P00AtanDown q11EdgeS005G013082P00AtanUp q11EdgeS005G013082P00AtanH0 q11EdgeS005G013082P00AtanP6 q11EdgeS005G013082P00AtanSeries
    q11EdgeS005G013082P00AtanDown_exact q11EdgeS005G013082P00AtanUp_exact q11EdgeS005G013082P00AtanH0_exact q11EdgeS005G013082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P00AtanDown = N3.frac (-1462503445) (137438953472) := by simp only [q11EdgeS005G013082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G013082P00AtanUp = N3.frac (-11700027559) (1099511627776) := by simp only [q11EdgeS005G013082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G013082P00AtanH0 = N3.frac (1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_54dace08a29cd9fe
  have hBridge7 : q11EdgeS005G013082P00AtanP6 = N3.frac (95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a3ea4c91bc291d80
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1462503445 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G013082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-1462503445 : Int) * (1666538069470104686283459055621195748750115631595773619001880101841452991071340286428620158870870334643177587620057 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (-2437317667823677428200203115362445397566398555357169765230367110420075843247389409669143728945095174563950067641122713596365 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanH0) = N3.frac (-2437317667823677428200203115362445397566398555357169765230367110420075843247389409669143728945095174563950067641122713596365) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G013082P00AtanDown) = N3.frac (1462503445) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1462503445) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1462503445 : Int) * (95755289381751660077888060928461511621357535411003028994043419075516671193314318329709572173100972734619140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (140042440597783722998380257432244859296142931115301420809223384877521846775154451525026895152636308957231563927001953125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G013082P00AtanDown) * q11EdgeS005G013082P00AtanP6) = N3.frac (140042440597783722998380257432244859296142931115301420809223384877521846775154451525026895152636308957231563927001953125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (140042440597783722998380257432244859296142931115301420809223384877521846775154451525026895152636308957231563927001953125 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (10772495430598747922952327494788066099703302393484724677632568067501680521165727040386684242510485304402427994384765625 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G013082P00AtanDown) * q11EdgeS005G013082P00AtanP6) / (13 : Rat)) = N3.frac (10772495430598747922952327494788066099703302393484724677632568067501680521165727040386684242510485304402427994384765625) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-2437317667823677428200203115362445397566398555357169765230367110420075843247389409669143728945095174563950067641122713596365 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (10772495430598747922952327494788066099703302393484724677632568067501680521165727040386684242510485304402427994384765625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanH0) - (((-q11EdgeS005G013082P00AtanDown) * q11EdgeS005G013082P00AtanP6) / (13 : Rat))) = N3.frac (-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-2437317667823677428200203115362445397566398555357169765230367110420075843247389409669143728945095174563950067641122713596365 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (10772495430598747922952327494788066099703302393484724677632568067501680521165727040386684242510485304402427994384765625 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-46039629050546183267968628846161981642878504096163775662791737853181328748922417069641266889242040662057290446767001891145674328880600871812682035 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanH0) + (((-q11EdgeS005G013082P00AtanDown) * q11EdgeS005G013082P00AtanP6) / (13 : Rat))) = N3.frac (-46039629050546183267968628846161981642878504096163775662791737853181328748922417069641266889242040662057290446767001891145674328880600871812682035) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-11700027559 : Int) * 137438953472 - (-1462503445 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G013082P00AtanUp - q11EdgeS005G013082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-46039629050546183267968628846161981642878504096163775662791737853181328748922417069641266889242040662057290446767001891145674328880600871812682035 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 481 : Nat) : Int)) * (((693 * 2 ^ 481 : Nat) : Int) : Int) = (-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499 : Int) * ((693 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanH0) + (((-q11EdgeS005G013082P00AtanDown) * q11EdgeS005G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P00AtanUp - q11EdgeS005G013082P00AtanDown)) = N3.frac (-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499) (((693 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G013082P00AtanSeries.lo = N3.frac (-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bd72ab312cfb3f46
  have hBridge53 : q11EdgeS005G013082P00AtanSeries.hi = N3.frac (-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1fd5670553aaf729
  have hInt54 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285 : Int) * ((693 * 2 ^ 481 : Nat) : Int) = (-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285 : Int) * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanH0) - (((-q11EdgeS005G013082P00AtanDown) * q11EdgeS005G013082P00AtanP6) / (13 : Rat))) = q11EdgeS005G013082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499 : Int) * ((693 * 2 ^ 481 : Nat) : Int) = (-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499 : Int) * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G013082P00AtanDown * q11EdgeS005G013082P00AtanH0) + (((-q11EdgeS005G013082P00AtanDown) * q11EdgeS005G013082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G013082P00AtanUp - q11EdgeS005G013082P00AtanDown)) = q11EdgeS005G013082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_89c7806e8308c429 : q11EdgeS005G013082P00AtanShifted.lo = N3.frac (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2e0130bf8acbb69 : q11EdgeS005G013082P00AtanShifted.hi = N3.frac (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanShifted_exact : atanS q11EdgeS005G013082P00AtanReduced = q11EdgeS005G013082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G013082P00AtanReduced q11EdgeS005G013082P00AtanRatio q11EdgeS005G013082P00AtanIndex q11EdgeS005G013082P00AtanSeries q11EdgeS005G013082P00AtanShifted
    q11EdgeS005G013082P00AtanIndex_exact q11EdgeS005G013082P00AtanRatio_exact q11EdgeS005G013082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G013082P00AtanSeries.lo = N3.frac (-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bd72ab312cfb3f46
  have hBridge9 : q11EdgeS005G013082P00AtanSeries.hi = N3.frac (-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499) (((693 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1fd5670553aaf729
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((693 * 2 ^ 481 : Nat) : Int) + (-46039629050546183267968643776840648452743125308089683439051352041958446118750820268380608446571242997754968422711362010678306230645801089097838285 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) = (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Int) * 1000000000000000000000 * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G013082P00AtanSeries.lo) = N3.frac (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((693 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((693 * 2 ^ 481 : Nat) : Int) + (-46039629046611032987211944665297283214234854546889764233445554917438573217420987173839823444983834426552304892598186051511748849912323692682760499 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) = (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Int) * 1000000000000000000000 * ((693 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G013082P00AtanSeries.hi) = N3.frac (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G013082P00AtanShifted.lo = N3.frac (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89c7806e8308c429
  have hBridge21 : q11EdgeS005G013082P00AtanShifted.hi = N3.frac (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2e0130bf8acbb69
  have hInt22 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G013082P00AtanSeries.lo) = q11EdgeS005G013082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) = (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G013082P00AtanSeries.hi) = q11EdgeS005G013082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G013082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a2164bb2100d788c : q11EdgeS005G013082P00AtanPositive.lo = N3.frac (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_458ccac2932145cf : q11EdgeS005G013082P00AtanPositive.hi = N3.frac (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G013082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G013082P00AtanPositive_exact : atanP q11EdgeS005G013082P00AtanMagnitude = q11EdgeS005G013082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G013082P00AtanMagnitude q11EdgeS005G013082P00AtanReduced q11EdgeS005G013082P00AtanShifted q11EdgeS005G013082P00AtanPositive
    q11EdgeS005G013082P00AtanReduced_exact q11EdgeS005G013082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P00AtanMagnitude = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (114459129022021288431 : Int) * 1 ≤ (1 : Int) * 235140544831250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G013082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P00AtanShifted.lo = N3.frac (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_89c7806e8308c429
  have hBridge10 : q11EdgeS005G013082P00AtanShifted.hi = N3.frac (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2e0130bf8acbb69
  have hBridge11 : q11EdgeS005G013082P00AtanPositive.lo = N3.frac (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2164bb2100d788c
  have hBridge12 : q11EdgeS005G013082P00AtanPositive.hi = N3.frac (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_458ccac2932145cf
  have hInt13 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt14 : (((330448150634765625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt15 : (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) = (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G013082P00AtanShifted.lo = q11EdgeS005G013082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : (((66089630126953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt19 : (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) = (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G013082P00AtanShifted.hi = q11EdgeS005G013082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G013082P00AtanValue_exact : atanI q11EdgeS005G013082P00AtanArgument = q11EdgeS005G013082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G013082P00AtanArgument q11EdgeS005G013082P00AtanMagnitude q11EdgeS005G013082P00AtanPositive q11EdgeS005G013082P00AtanValue
    q11EdgeS005G013082P00AtanMagnitude_exact q11EdgeS005G013082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P00AtanArgument = N3.frac (114459129022021288431) (235140544831250000000) := by simp only [q11EdgeS005G013082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (235140544831250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 235140544831250000000 ≤ (114459129022021288431 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G013082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G013082P00AtanPositive.lo = N3.frac (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127) (((330448150634765625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a2164bb2100d788c
  have hBridge10 : q11EdgeS005G013082P00AtanPositive.hi = N3.frac (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549) (((66089630126953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_458ccac2932145cf
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (498086351307 : Int) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) ≤ (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1624989645787155042319312762749786041616148357902152801285877162257544864299631155337444156269662928148320036535224693773951690284430113222065735256581833125527552 rfl
  have hInt13 : (934622118563610506285596040432144836278621125310401697087393558845435047650521711882314570121705587009066531119424578684213498984253073936858405479292779760050127 : Int) * 1099511627776 < ((498086351307 : Int)+1) * ((330448150634765625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 438162424610205393497878247006935693273624546366898757728820649842276812910316025165802274530774938075740082394766827743368415407238189044302264743418166874472447 rfl
  have hBridge14 : (rdn q11EdgeS005G013082P00AtanPositive.lo) = N3.frac (498086351307) 1099511627776 := root129_rdn_cert (498086351307 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((498086351309 : Int)-1) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) < (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324997929611124512313399188615845805495176981317577268599859674592411927730180756530979291396406658556417659158062736077404822202763534401672862528507700548993023 rfl
  have hInt17 : (186924423713097386432927489279426072899111367674699095492896550261504681011849168182182437476298019306938867727195994364542940647992329548700203652191286585119549 : Int) * 1099511627776 ≤ (498086351309 : Int) * ((66089630126953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87632484468347574850039013335498541482777599536233043203079887827552407711808679569669994763680914688394364627935568226059198935570126051600737471492299451006976 rfl
  have hBridge18 : (rup q11EdgeS005G013082P00AtanPositive.hi) = N3.frac (498086351309) 1099511627776 := root129_rup_cert (498086351309 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G013082P00AtanValue.lo = N3.frac (498086351307) (1099511627776) := by simp only [q11EdgeS005G013082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G013082P00AtanValue.hi = N3.frac (498086351309) (1099511627776) := by simp only [q11EdgeS005G013082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (498086351307 : Int) * 1099511627776 = (498086351307 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G013082P00AtanPositive.lo) = q11EdgeS005G013082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (498086351309 : Int) * 1099511627776 = (498086351309 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G013082P00AtanPositive.hi) = q11EdgeS005G013082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G013082P00 : EV := ⟨⟨((20002745725 : Rat) / 274877906944), ((80010982915 : Rat) / 1099511627776)⟩, ⟨((225213258673 : Rat) / 1099511627776), ((450426517387 : Rat) / 2199023255552)⟩, ⟨((498086351307 : Rat) / 1099511627776), ((498086351309 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G013082P00AtU_exact : edge q11EdgeS005G013082P00U q11EdgeS005G013082Y = q11EdgeS005G013082P00 := by
  refine q11Edge082_exact q11EdgeS005G013082P00U q11EdgeS005G013082Y q11EdgeS005G013082P00LogArgument q11EdgeS005G013082P00AtanArgument q11EdgeS005G013082P00LogValue q11EdgeS005G013082P00AtanValue q11EdgeS005G013082P00
    q11EdgeS005G013082P00LogArgument_exact q11EdgeS005G013082P00AtanArgument_exact q11EdgeS005G013082P00LogValue_exact q11EdgeS005G013082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G013082P00U = N3.frac (114459129022021288431) (213081574157867845000) := by simp only [q11EdgeS005G013082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 213081574157867845000 ≤ (114459129022021288431 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G013082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (42616314831573569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 42616314831573569 ≤ (47028108966250000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G013082P00LogValue.lo = N3.frac (225213258673) (549755813888) := by simp only [q11EdgeS005G013082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G013082P00LogValue.hi = N3.frac (450426517387) (1099511627776) := by simp only [q11EdgeS005G013082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (225213258673 : Int) * (1099511627776 : Int) = (225213258673 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.lo) = N3.frac (225213258673) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (450426517387 : Int) * (2199023255552 : Int) = (450426517387 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.hi) = N3.frac (450426517387) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G013082P00AtanValue.lo = N3.frac (498086351307) (1099511627776) := by simp only [q11EdgeS005G013082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G013082P00AtanValue.hi = N3.frac (498086351309) (1099511627776) := by simp only [q11EdgeS005G013082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((225213258673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-874298369103 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.lo) - (1 : Rat)) = N3.frac (-874298369103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (114459129022021288431 : Int) * (-874298369103 : Int) * (234285668451389730653439262720000 : Int) = (-100071429832903067847770061747393 : Int) * 213081574157867845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.lo) - (1 : Rat))) = N3.frac (-100071429832903067847770061747393) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (47028108966250000 : Int) * (498086351307 : Int) * (2928570855642371633167990784 : Int) = (1464003700241717131649296875 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G013082Y * q11EdgeS005G013082P00AtanValue.lo) = N3.frac (1464003700241717131649296875) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (234285668451389730653439262720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-100071429832903067847770061747393 : Int) * 2928570855642371633167990784 + (1464003700241717131649296875 : Int) * 234285668451389730653439262720000) * (234285668451389730653439262720000 : Int) = (17048866186434302684173688252607 : Int) * 234285668451389730653439262720000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P00AtanValue.lo)) = N3.frac (17048866186434302684173688252607) (234285668451389730653439262720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((450426517387 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1748596738165 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1748596738165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (213081574157867845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (93714267380555892261375705088000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (114459129022021288431 : Int) * (-1748596738165 : Int) * (93714267380555892261375705088000 : Int) = (-40028571932222662281127450133823 : Int) * 213081574157867845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.hi) - (1 : Rat))) = N3.frac (-40028571932222662281127450133823) (93714267380555892261375705088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42616314831573569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (47028108966250000 : Int) * (498086351309 : Int) * (2928570855642371633167990784 : Int) = (1464003700247595645270078125 : Int) * 42616314831573569 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G013082Y * q11EdgeS005G013082P00AtanValue.hi) = N3.frac (1464003700247595645270078125) (2928570855642371633167990784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (93714267380555892261375705088000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2928570855642371633167990784 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (93714267380555892261375705088000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-40028571932222662281127450133823 : Int) * 2928570855642371633167990784 + (1464003700247595645270078125 : Int) * 93714267380555892261375705088000) * (93714267380555892261375705088000 : Int) = (6819546475700398367515049866177 : Int) * 93714267380555892261375705088000 * 2928570855642371633167990784 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P00AtanValue.hi)) = N3.frac (6819546475700398367515049866177) (93714267380555892261375705088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (234285668451389730653439262720000 : Nat) := by decide +kernel
  have hInt79 : (80010982900 : Int) * 234285668451389730653439262720000 ≤ (17048866186434302684173688252607 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (17048866186434302684173688252607 : Int) * 1099511627776 < ((80010982900 : Int)+1) * 234285668451389730653439262720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P00AtanValue.lo))) = N3.frac (80010982900) 1099511627776 := root129_rdn_cert (80010982900 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (93714267380555892261375705088000 : Nat) := by decide +kernel
  have hInt83 : ((80010982915 : Int)-1) * 93714267380555892261375705088000 < (6819546475700398367515049866177 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6819546475700398367515049866177 : Int) * 1099511627776 ≤ (80010982915 : Int) * 93714267380555892261375705088000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P00AtanValue.hi))) = N3.frac (80010982915) 1099511627776 := root129_rup_cert (80010982915 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G013082P00.g.lo = N3.frac (20002745725) (274877906944) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (80010982900 : Int) * 274877906944 = (20002745725 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P00AtanValue.lo))) = q11EdgeS005G013082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G013082P00.g.hi = N3.frac (80010982915) (1099511627776) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (80010982915 : Int) * 1099511627776 = (80010982915 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G013082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G013082Y * q11EdgeS005G013082P00AtanValue.hi))) = q11EdgeS005G013082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G013082P00.l.lo = N3.frac (225213258673) (1099511627776) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (225213258673 : Int) * 1099511627776 = (225213258673 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.lo) = q11EdgeS005G013082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G013082P00.l.hi = N3.frac (450426517387) (2199023255552) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (450426517387 : Int) * 2199023255552 = (450426517387 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G013082P00LogValue.hi) = q11EdgeS005G013082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G013082P00.a.lo = N3.frac (498086351307) (1099511627776) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (498086351307 : Int) * 1099511627776 = (498086351307 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G013082P00AtanValue.lo = q11EdgeS005G013082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G013082P00.a.hi = N3.frac (498086351309) (1099511627776) := by simp only [q11EdgeS005G013082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (498086351309 : Int) * 1099511627776 = (498086351309 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G013082P00AtanValue.hi = q11EdgeS005G013082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G013082P00_exact : edge (q11EdgeS005G013082X - pinnedEdge 0) q11EdgeS005G013082Y = q11EdgeS005G013082P00 := by
  rw [q11EdgeS005G013082P00U_exact]
  exact q11EdgeS005G013082P00AtU_exact

end Li2Lean.P0.Q11Data
end
