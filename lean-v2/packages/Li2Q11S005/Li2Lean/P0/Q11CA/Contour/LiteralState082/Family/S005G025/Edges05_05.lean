/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G025.Coordinates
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

def q11EdgeS005G025082P05U : Rat := ((-14721295607689705253147 : Rat) / 20593831064855350422500)
def q11EdgeS005G025082P05LogArgument : Rat := ((453931193087004066152611826386676567353403609 : Rat) / 424105877927801256299703673425270928506250000)
def q11EdgeS005G025082P05AtanArgument : Rat := ((-14721295607689705253147 : Rat) / 15401774206825000000000)
theorem q11EdgeS005G025082P05U_exact : q11EdgeS005G025082X - pinnedEdge 5 = q11EdgeS005G025082P05U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (28 : Int) * 41187662129710700845000) * (20593831064855350422500 : Int) = (-14721295607689705253147 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 5) = N3.frac (-14721295607689705253147) (20593831064855350422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P05U = N3.frac (-14721295607689705253147) (20593831064855350422500) := by simp only [q11EdgeS005G025082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-14721295607689705253147 : Int) * 20593831064855350422500 = (-14721295607689705253147 : Int) * 20593831064855350422500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 5) = q11EdgeS005G025082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P05LogArgument_exact : q11EdgeS005G025082P05U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P05LogArgument := by
  have hBridge1 : q11EdgeS005G025082P05U = N3.frac (-14721295607689705253147) (20593831064855350422500) := by simp only [q11EdgeS005G025082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-14721295607689705253147 : Int) * (-14721295607689705253147 : Int) * (424105877927801256299703673425270928506250000 : Int) = (216716544368984208276031201386676567353403609 : Int) * 20593831064855350422500 * 20593831064855350422500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P05U * q11EdgeS005G025082P05U) = N3.frac (216716544368984208276031201386676567353403609) (424105877927801256299703673425270928506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05U ^ 2) = (q11EdgeS005G025082P05U * q11EdgeS005G025082P05U) := pow_two q11EdgeS005G025082P05U
  have hBridge8 : (q11EdgeS005G025082P05U ^ 2) = N3.frac (216716544368984208276031201386676567353403609) (424105877927801256299703673425270928506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6160709682730000000 : Int) * (6160709682730000000 : Int) * (67856940468448201007952587748043348561 : Int) = (37954343794883177260252900000000000000 : Int) * 8237532425942140169 * 8237532425942140169 := by decide +kernel
  have hBridge14 : (q11EdgeS005G025082Y * q11EdgeS005G025082Y) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G025082Y ^ 2) = (q11EdgeS005G025082Y * q11EdgeS005G025082Y) := pow_two q11EdgeS005G025082Y
  have hBridge16 : (q11EdgeS005G025082Y ^ 2) = N3.frac (37954343794883177260252900000000000000) (67856940468448201007952587748043348561) := hBridge15.trans hBridge14
  have hInt17 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67856940468448201007952587748043348561 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((216716544368984208276031201386676567353403609 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 424105877927801256299703673425270928506250000) * (424105877927801256299703673425270928506250000 : Int) = (453931193087004066152611826386676567353403609 : Int) * 424105877927801256299703673425270928506250000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P05U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P05LogArgument = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (453931193087004066152611826386676567353403609 : Int) * 424105877927801256299703673425270928506250000 = (453931193087004066152611826386676567353403609 : Int) * 424105877927801256299703673425270928506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P05U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P05AtanArgument_exact : q11EdgeS005G025082P05U / q11EdgeS005G025082Y = q11EdgeS005G025082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P05U = N3.frac (-14721295607689705253147) (20593831064855350422500) := by simp only [q11EdgeS005G025082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-14721295607689705253147 : Int) * 8237532425942140169 * (15401774206825000000000 : Int) = (-14721295607689705253147 : Int) * 20593831064855350422500 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P05U / q11EdgeS005G025082Y) = N3.frac (-14721295607689705253147) (15401774206825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P05AtanArgument = N3.frac (-14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-14721295607689705253147 : Int) * 15401774206825000000000 = (-14721295607689705253147 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P05U / q11EdgeS005G025082Y) = q11EdgeS005G025082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P05LogK : Int := 0
def q11EdgeS005G025082P05LogDown : Rat := ((588417481323 : Rat) / 549755813888)
def q11EdgeS005G025082P05LogUp : Rat := ((1176834962647 : Rat) / 1099511627776)
def q11EdgeS005G025082P05LogY : Rat := ((38661667435 : Rat) / 1138173295211)
theorem q11EdgeS005G025082P05LogK_exact : logRed q11EdgeS005G025082P05LogArgument = q11EdgeS005G025082P05LogK := by
  have hBridge1 : q11EdgeS005G025082P05LogArgument = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (424105877927801256299703673425270928506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-116048621629784404198405560624756668293076711 : Int) * 453931193087004066152611826386676567353403609 + (124209759906883746384590474648111638190124461 : Int) * 424105877927801256299703673425270928506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P05LogArgument.num = (453931193087004066152611826386676567353403609 : Int) ∧ q11EdgeS005G025082P05LogArgument.den = (424105877927801256299703673425270928506250000 : Nat) := N3.canonical hInt2 (-116048621629784404198405560624756668293076711) (124209759906883746384590474648111638190124461) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 453931193087004066152611826386676567353403609 := by decide +kernel
  have hInt6 : (453931193087004066152611826386676567353403609 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 453931193087004066152611826386676567353403609 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 424105877927801256299703673425270928506250000 := by decide +kernel
  have hInt9 : (424105877927801256299703673425270928506250000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 424105877927801256299703673425270928506250000 = 148 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (453931193087004066152611826386676567353403609 : Int) * 1 * (424105877927801256299703673425270928506250000 : Int) = (453931193087004066152611826386676567353403609 : Int) * 424105877927801256299703673425270928506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P05LogArgument / pow2z (0 : Int)) = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (424105877927801256299703673425270928506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (453931193087004066152611826386676567353403609 : Int) * 3 ≤ (4 : Int) * 424105877927801256299703673425270928506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G025082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (424105877927801256299703673425270928506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 424105877927801256299703673425270928506250000 ≤ (453931193087004066152611826386676567353403609 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 148 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 453931193087004066152611826386676567353403609 : Int) - (Nat.log2 424105877927801256299703673425270928506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G025082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G025082P05LogDown_exact : rdn (q11EdgeS005G025082P05LogArgument / pow2z q11EdgeS005G025082P05LogK) = q11EdgeS005G025082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogArgument = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (453931193087004066152611826386676567353403609 : Int) * 1 * (424105877927801256299703673425270928506250000 : Int) = (453931193087004066152611826386676567353403609 : Int) * 424105877927801256299703673425270928506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P05LogArgument / pow2z q11EdgeS005G025082P05LogK) = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (424105877927801256299703673425270928506250000 : Nat) := by decide +kernel
  have hInt17 : (1176834962646 : Int) * 424105877927801256299703673425270928506250000 ≤ (453931193087004066152611826386676567353403609 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (453931193087004066152611826386676567353403609 : Int) * 1099511627776 < ((1176834962646 : Int)+1) * 424105877927801256299703673425270928506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G025082P05LogArgument / pow2z q11EdgeS005G025082P05LogK)) = N3.frac (1176834962646) 1099511627776 := root129_rdn_cert (1176834962646 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P05LogDown = N3.frac (588417481323) (549755813888) := by simp only [q11EdgeS005G025082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1176834962646 : Int) * 549755813888 = (588417481323 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G025082P05LogArgument / pow2z q11EdgeS005G025082P05LogK)) = q11EdgeS005G025082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P05LogUp_exact : rup (q11EdgeS005G025082P05LogArgument / pow2z q11EdgeS005G025082P05LogK) = q11EdgeS005G025082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G025082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G025082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogArgument = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (453931193087004066152611826386676567353403609 : Int) * 1 * (424105877927801256299703673425270928506250000 : Int) = (453931193087004066152611826386676567353403609 : Int) * 424105877927801256299703673425270928506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P05LogArgument / pow2z q11EdgeS005G025082P05LogK) = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (424105877927801256299703673425270928506250000 : Nat) := by decide +kernel
  have hInt17 : ((1176834962647 : Int)-1) * 424105877927801256299703673425270928506250000 < (453931193087004066152611826386676567353403609 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (453931193087004066152611826386676567353403609 : Int) * 1099511627776 ≤ (1176834962647 : Int) * 424105877927801256299703673425270928506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G025082P05LogArgument / pow2z q11EdgeS005G025082P05LogK)) = N3.frac (1176834962647) 1099511627776 := root129_rup_cert (1176834962647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G025082P05LogUp = N3.frac (1176834962647) (1099511627776) := by simp only [q11EdgeS005G025082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1176834962647 : Int) * 1099511627776 = (1176834962647 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G025082P05LogArgument / pow2z q11EdgeS005G025082P05LogK)) = q11EdgeS005G025082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G025082P05LogY_exact : logCoordinate q11EdgeS005G025082P05LogDown = q11EdgeS005G025082P05LogY := by
  have hBridge1 : q11EdgeS005G025082P05LogDown = N3.frac (588417481323) (549755813888) := by simp only [q11EdgeS005G025082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((588417481323 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (38661667435 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P05LogDown - (1 : Rat)) = N3.frac (38661667435) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((588417481323 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1138173295211 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P05LogDown + (1 : Rat)) = N3.frac (1138173295211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38661667435 : Int) * 549755813888 * (1138173295211 : Int) = (38661667435 : Int) * 549755813888 * (1138173295211 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P05LogDown - (1 : Rat)) / (q11EdgeS005G025082P05LogDown + (1 : Rat))) = N3.frac (38661667435) (1138173295211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P05LogDown = ((q11EdgeS005G025082P05LogDown - (1 : Rat)) / (q11EdgeS005G025082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P05LogDown = N3.frac (38661667435) (1138173295211) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38661667435 : Int) * 1138173295211 = (38661667435 : Int) * 1138173295211 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P05LogDown = q11EdgeS005G025082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P05LogH0 : Rat := ((2529206383278577765383897411397270199713062043298888192574368883432654422823745964636223445038441961205969377425678910109468 : Rat) / 2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493)
def q11EdgeS005G025082P05LogH1 : Rat := ((650998397526887310296743745671993349999386816987432267163819571158076248726448838023962334192717671 : Rat) / 1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333)
def q11EdgeS005G025082P05LogH2 : Rat := ((1507792886962966742876138946623032494276560649759345967665616315206067697248 : Rat) / 7532750597592521800787923875528901167160779317083141539101218593734258066865)
def q11EdgeS005G025082P05LogH3 : Rat := ((166287154652470923506719068583830481722685499703359 : Rat) / 1162965418849661943639049888016368097325541330712613)
def q11EdgeS005G025082P05LogH4 : Rat := ((14263275470005818566192756 : Rat) / 128248406543215149397917579)
def q11EdgeS005G025082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P05LogP1 : Rat := ((1494724528854539479225 : Rat) / 1295438449931466155534521)
def q11EdgeS005G025082P05LogP2 : Rat := ((2234201417159425024214145583154134206600625 : Rat) / 1678160777560839745510894499302118466559222699441)
def q11EdgeS005G025082P05LogP3 : Rat := ((3339515660629765985573049366695736984716641465444256645059515625 : Rat) / 2173953996419198210905605736083376960219561130471325119509731195882902761)
def q11EdgeS005G025082P05LogP4 : Rat := ((4991655972437183119034423085000196853104116270128725406169223931223154151318250390625 : Rat) / 2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481)
def q11EdgeS005G025082P05LogP5 : Rat := ((7461150621605116642405127278044860209067521654599354924157551961024708771910253758642163286042840322265625 : Rat) / 3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601)
def q11EdgeS005G025082P05LogP6 : Rat := ((11152364847591462342309670064651786454474729244545284395698615735488666040055945839052110993976986546060317698778698359619140625 : Rat) / 4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121)
theorem q11EdgeS005G025082P05LogH6_exact : hsum (q11EdgeS005G025082P05LogY ^ 2) 6 0 = q11EdgeS005G025082P05LogH6 := by
  have hBridge1 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge8 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P05LogH5_exact : hsum (q11EdgeS005G025082P05LogY ^ 2) 5 1 = q11EdgeS005G025082P05LogH5 := by
  have hBridge1 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge8 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494724528854539479225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1295438449931466155534521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH6)) = q11EdgeS005G025082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 5 0 q11EdgeS005G025082P05LogH6 q11EdgeS005G025082P05LogH5 q11EdgeS005G025082P05LogH6_exact hBridge32
theorem q11EdgeS005G025082P05LogH4_exact : hsum (q11EdgeS005G025082P05LogY ^ 2) 4 2 = q11EdgeS005G025082P05LogH4 := by
  have hBridge1 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge8 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogH4 = N3.frac (14263275470005818566192756) (128248406543215149397917579) := by simp only [q11EdgeS005G025082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14249822949246127710879731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494724528854539479225 : Int) * (1 : Int) * (14249822949246127710879731 : Int) = (1494724528854539479225 : Int) * 1295438449931466155534521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH5) = N3.frac (1494724528854539479225) (14249822949246127710879731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14249822949246127710879731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (128248406543215149397917579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14249822949246127710879731 + (1494724528854539479225 : Int) * 9) * (128248406543215149397917579 : Int) = (14263275470005818566192756 : Int) * 9 * 14249822949246127710879731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH5)) = N3.frac (14263275470005818566192756) (128248406543215149397917579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128248406543215149397917579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (128248406543215149397917579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14263275470005818566192756 : Int) * 128248406543215149397917579 = (14263275470005818566192756 : Int) * 128248406543215149397917579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH5)) = q11EdgeS005G025082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 4 1 q11EdgeS005G025082P05LogH5 q11EdgeS005G025082P05LogH4 q11EdgeS005G025082P05LogH5_exact hBridge32
theorem q11EdgeS005G025082P05LogH3_exact : hsum (q11EdgeS005G025082P05LogY ^ 2) 3 3 = q11EdgeS005G025082P05LogH3 := by
  have hBridge1 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge8 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogH3 = N3.frac (166287154652470923506719068583830481722685499703359) (1162965418849661943639049888016368097325541330712613) := by simp only [q11EdgeS005G025082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P05LogH4 = N3.frac (14263275470005818566192756) (128248406543215149397917579) := by simp only [q11EdgeS005G025082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (128248406543215149397917579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (166137916978523134805578555430909728189363047244659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494724528854539479225 : Int) * (14263275470005818566192756 : Int) * (166137916978523134805578555430909728189363047244659 : Int) = (21319667706826957305787593274393361903207494100 : Int) * 1295438449931466155534521 * 128248406543215149397917579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH4) = N3.frac (21319667706826957305787593274393361903207494100) (166137916978523134805578555430909728189363047244659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (166137916978523134805578555430909728189363047244659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1162965418849661943639049888016368097325541330712613 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 166137916978523134805578555430909728189363047244659 + (21319667706826957305787593274393361903207494100 : Int) * 7) * (1162965418849661943639049888016368097325541330712613 : Int) = (166287154652470923506719068583830481722685499703359 : Int) * 7 * 166137916978523134805578555430909728189363047244659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH4)) = N3.frac (166287154652470923506719068583830481722685499703359) (1162965418849661943639049888016368097325541330712613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1162965418849661943639049888016368097325541330712613 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1162965418849661943639049888016368097325541330712613 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (166287154652470923506719068583830481722685499703359 : Int) * 1162965418849661943639049888016368097325541330712613 = (166287154652470923506719068583830481722685499703359 : Int) * 1162965418849661943639049888016368097325541330712613 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH4)) = q11EdgeS005G025082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 3 2 q11EdgeS005G025082P05LogH4 q11EdgeS005G025082P05LogH3 q11EdgeS005G025082P05LogH4_exact hBridge32
theorem q11EdgeS005G025082P05LogH2_exact : hsum (q11EdgeS005G025082P05LogY ^ 2) 2 4 = q11EdgeS005G025082P05LogH2 := by
  have hBridge1 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge8 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogH2 = N3.frac (1507792886962966742876138946623032494276560649759345967665616315206067697248) (7532750597592521800787923875528901167160779317083141539101218593734258066865) := by simp only [q11EdgeS005G025082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P05LogH3 = N3.frac (166287154652470923506719068583830481722685499703359) (1162965418849661943639049888016368097325541330712613) := by simp only [q11EdgeS005G025082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1162965418849661943639049888016368097325541330712613 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1506550119518504360157584775105780233432155863416628307820243718746851613373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494724528854539479225 : Int) * (166287154652470923506719068583830481722685499703359 : Int) * (1506550119518504360157584775105780233432155863416628307820243718746851613373 : Int) = (248553488892476543710834303450452168880957268543531969074519291843216775 : Int) * 1295438449931466155534521 * 1162965418849661943639049888016368097325541330712613 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH3) = N3.frac (248553488892476543710834303450452168880957268543531969074519291843216775) (1506550119518504360157584775105780233432155863416628307820243718746851613373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1506550119518504360157584775105780233432155863416628307820243718746851613373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7532750597592521800787923875528901167160779317083141539101218593734258066865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1506550119518504360157584775105780233432155863416628307820243718746851613373 + (248553488892476543710834303450452168880957268543531969074519291843216775 : Int) * 5) * (7532750597592521800787923875528901167160779317083141539101218593734258066865 : Int) = (1507792886962966742876138946623032494276560649759345967665616315206067697248 : Int) * 5 * 1506550119518504360157584775105780233432155863416628307820243718746851613373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH3)) = N3.frac (1507792886962966742876138946623032494276560649759345967665616315206067697248) (7532750597592521800787923875528901167160779317083141539101218593734258066865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7532750597592521800787923875528901167160779317083141539101218593734258066865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7532750597592521800787923875528901167160779317083141539101218593734258066865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1507792886962966742876138946623032494276560649759345967665616315206067697248 : Int) * 7532750597592521800787923875528901167160779317083141539101218593734258066865 = (1507792886962966742876138946623032494276560649759345967665616315206067697248 : Int) * 7532750597592521800787923875528901167160779317083141539101218593734258066865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH3)) = q11EdgeS005G025082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 2 3 q11EdgeS005G025082P05LogH3 q11EdgeS005G025082P05LogH2 q11EdgeS005G025082P05LogH3_exact hBridge32
theorem q11EdgeS005G025082P05LogH1_exact : hsum (q11EdgeS005G025082P05LogY ^ 2) 1 5 = q11EdgeS005G025082P05LogH1 := by
  have hBridge1 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge8 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogH1 = N3.frac (650998397526887310296743745671993349999386816987432267163819571158076248726448838023962334192717671) (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333) := by simp only [q11EdgeS005G025082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P05LogH2 = N3.frac (1507792886962966742876138946623032494276560649759345967665616315206067697248) (7532750597592521800787923875528901167160779317083141539101218593734258066865) := by simp only [q11EdgeS005G025082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7532750597592521800787923875528901167160779317083141539101218593734258066865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494724528854539479225 : Int) * (1507792886962966742876138946623032494276560649759345967665616315206067697248 : Int) * (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 : Int) = (450747002515189273325945408354379938612436215744851329175434146672213643287984047502080177134560 : Int) * 1295438449931466155534521 * 7532750597592521800787923875528901167160779317083141539101218593734258066865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH2) = N3.frac (450747002515189273325945408354379938612436215744851329175434146672213643287984047502080177134560) (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 + (450747002515189273325945408354379938612436215744851329175434146672213643287984047502080177134560 : Int) * 3) * (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 : Int) = (650998397526887310296743745671993349999386816987432267163819571158076248726448838023962334192717671 : Int) * 3 * 1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH2)) = N3.frac (650998397526887310296743745671993349999386816987432267163819571158076248726448838023962334192717671) (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (650998397526887310296743745671993349999386816987432267163819571158076248726448838023962334192717671 : Int) * 1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 = (650998397526887310296743745671993349999386816987432267163819571158076248726448838023962334192717671 : Int) * 1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH2)) = q11EdgeS005G025082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 1 4 q11EdgeS005G025082P05LogH2 q11EdgeS005G025082P05LogH1 q11EdgeS005G025082P05LogH2_exact hBridge32
theorem q11EdgeS005G025082P05LogH0_exact : hsum (q11EdgeS005G025082P05LogY ^ 2) 0 6 = q11EdgeS005G025082P05LogH0 := by
  have hBridge1 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge8 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P05LogH0 = N3.frac (2529206383278577765383897411397270199713062043298888192574368883432654422823745964636223445038441961205969377425678910109468) (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493) := by simp only [q11EdgeS005G025082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P05LogH1 = N3.frac (650998397526887310296743745671993349999386816987432267163819571158076248726448838023962334192717671) (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333) := by simp only [q11EdgeS005G025082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1494724528854539479225 : Int) * (650998397526887310296743745671993349999386816987432267163819571158076248726448838023962334192717671 : Int) * (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 : Int) = (973063273028436833791425645262762683536793305287101242126180860128549378364937148271056712194591332954794657363794884975 : Int) * 1295438449931466155534521 * 1951642951573116363070253400790916910182323142315062247503932411034212105249482561929380762046749333 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH1) = N3.frac (973063273028436833791425645262762683536793305287101242126180860128549378364937148271056712194591332954794657363794884975) (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 + (973063273028436833791425645262762683536793305287101242126180860128549378364937148271056712194591332954794657363794884975 : Int) * 1) * (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 : Int) = (2529206383278577765383897411397270199713062043298888192574368883432654422823745964636223445038441961205969377425678910109468 : Int) * 1 * 2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH1)) = N3.frac (2529206383278577765383897411397270199713062043298888192574368883432654422823745964636223445038441961205969377425678910109468) (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2529206383278577765383897411397270199713062043298888192574368883432654422823745964636223445038441961205969377425678910109468 : Int) * 2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 = (2529206383278577765383897411397270199713062043298888192574368883432654422823745964636223445038441961205969377425678910109468 : Int) * 2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P05LogY ^ 2) * q11EdgeS005G025082P05LogH1)) = q11EdgeS005G025082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 0 5 q11EdgeS005G025082P05LogH1 q11EdgeS005G025082P05LogH0 q11EdgeS005G025082P05LogH1_exact hBridge32
theorem q11EdgeS005G025082P05LogP0_exact : (q11EdgeS005G025082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P05LogP0 := by
  have hBridge1 : q11EdgeS005G025082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P05LogP1_exact : (q11EdgeS005G025082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P05LogP1 := by
  have hBridge1 : q11EdgeS005G025082P05LogP1 = N3.frac (1494724528854539479225) (1295438449931466155534521) := by simp only [q11EdgeS005G025082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge10 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1494724528854539479225 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1 * 1295438449931466155534521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P05LogP0 * (q11EdgeS005G025082P05LogY ^ 2)) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1494724528854539479225 : Int) * 1295438449931466155534521 = (1494724528854539479225 : Int) * 1295438449931466155534521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P05LogP0 * (q11EdgeS005G025082P05LogY ^ 2)) = q11EdgeS005G025082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 0 q11EdgeS005G025082P05LogP0 q11EdgeS005G025082P05LogP1 q11EdgeS005G025082P05LogP0_exact hBridge19
theorem q11EdgeS005G025082P05LogP2_exact : (q11EdgeS005G025082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P05LogP2 := by
  have hBridge1 : q11EdgeS005G025082P05LogP2 = N3.frac (2234201417159425024214145583154134206600625) (1678160777560839745510894499302118466559222699441) := by simp only [q11EdgeS005G025082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P05LogP1 = N3.frac (1494724528854539479225) (1295438449931466155534521) := by simp only [q11EdgeS005G025082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge10 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge9.trans hBridge8
  have hInt11 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1678160777560839745510894499302118466559222699441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1494724528854539479225 : Int) * (1494724528854539479225 : Int) * (1678160777560839745510894499302118466559222699441 : Int) = (2234201417159425024214145583154134206600625 : Int) * 1295438449931466155534521 * 1295438449931466155534521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P05LogP1 * (q11EdgeS005G025082P05LogY ^ 2)) = N3.frac (2234201417159425024214145583154134206600625) (1678160777560839745510894499302118466559222699441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1678160777560839745510894499302118466559222699441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1678160777560839745510894499302118466559222699441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2234201417159425024214145583154134206600625 : Int) * 1678160777560839745510894499302118466559222699441 = (2234201417159425024214145583154134206600625 : Int) * 1678160777560839745510894499302118466559222699441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P05LogP1 * (q11EdgeS005G025082P05LogY ^ 2)) = q11EdgeS005G025082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 1 q11EdgeS005G025082P05LogP1 q11EdgeS005G025082P05LogP2 q11EdgeS005G025082P05LogP1_exact hBridge19
theorem q11EdgeS005G025082P05LogP3_exact : (q11EdgeS005G025082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P05LogP3 := by
  have hBridge1 : q11EdgeS005G025082P05LogP3 = N3.frac (3339515660629765985573049366695736984716641465444256645059515625) (2173953996419198210905605736083376960219561130471325119509731195882902761) := by simp only [q11EdgeS005G025082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P05LogP2 = N3.frac (2234201417159425024214145583154134206600625) (1678160777560839745510894499302118466559222699441) := by simp only [q11EdgeS005G025082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge10 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge9.trans hBridge8
  have hInt11 : (1678160777560839745510894499302118466559222699441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2173953996419198210905605736083376960219561130471325119509731195882902761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2234201417159425024214145583154134206600625 : Int) * (1494724528854539479225 : Int) * (2173953996419198210905605736083376960219561130471325119509731195882902761 : Int) = (3339515660629765985573049366695736984716641465444256645059515625 : Int) * 1678160777560839745510894499302118466559222699441 * 1295438449931466155534521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P05LogP2 * (q11EdgeS005G025082P05LogY ^ 2)) = N3.frac (3339515660629765985573049366695736984716641465444256645059515625) (2173953996419198210905605736083376960219561130471325119509731195882902761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2173953996419198210905605736083376960219561130471325119509731195882902761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2173953996419198210905605736083376960219561130471325119509731195882902761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3339515660629765985573049366695736984716641465444256645059515625 : Int) * 2173953996419198210905605736083376960219561130471325119509731195882902761 = (3339515660629765985573049366695736984716641465444256645059515625 : Int) * 2173953996419198210905605736083376960219561130471325119509731195882902761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P05LogP2 * (q11EdgeS005G025082P05LogY ^ 2)) = q11EdgeS005G025082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 2 q11EdgeS005G025082P05LogP2 q11EdgeS005G025082P05LogP3 q11EdgeS005G025082P05LogP2_exact hBridge19
theorem q11EdgeS005G025082P05LogP4_exact : (q11EdgeS005G025082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P05LogP4 := by
  have hBridge1 : q11EdgeS005G025082P05LogP4 = N3.frac (4991655972437183119034423085000196853104116270128725406169223931223154151318250390625) (2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481) := by simp only [q11EdgeS005G025082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P05LogP3 = N3.frac (3339515660629765985573049366695736984716641465444256645059515625) (2173953996419198210905605736083376960219561130471325119509731195882902761) := by simp only [q11EdgeS005G025082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge10 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge9.trans hBridge8
  have hInt11 : (2173953996419198210905605736083376960219561130471325119509731195882902761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3339515660629765985573049366695736984716641465444256645059515625 : Int) * (1494724528854539479225 : Int) * (2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481 : Int) = (4991655972437183119034423085000196853104116270128725406169223931223154151318250390625 : Int) * 2173953996419198210905605736083376960219561130471325119509731195882902761 * 1295438449931466155534521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P05LogP3 * (q11EdgeS005G025082P05LogY ^ 2)) = N3.frac (4991655972437183119034423085000196853104116270128725406169223931223154151318250390625) (2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4991655972437183119034423085000196853104116270128725406169223931223154151318250390625 : Int) * 2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481 = (4991655972437183119034423085000196853104116270128725406169223931223154151318250390625 : Int) * 2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P05LogP3 * (q11EdgeS005G025082P05LogY ^ 2)) = q11EdgeS005G025082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 3 q11EdgeS005G025082P05LogP3 q11EdgeS005G025082P05LogP4 q11EdgeS005G025082P05LogP3_exact hBridge19
theorem q11EdgeS005G025082P05LogP5_exact : (q11EdgeS005G025082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P05LogP5 := by
  have hBridge1 : q11EdgeS005G025082P05LogP5 = N3.frac (7461150621605116642405127278044860209067521654599354924157551961024708771910253758642163286042840322265625) (3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601) := by simp only [q11EdgeS005G025082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P05LogP4 = N3.frac (4991655972437183119034423085000196853104116270128725406169223931223154151318250390625) (2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481) := by simp only [q11EdgeS005G025082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge10 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge9.trans hBridge8
  have hInt11 : (2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4991655972437183119034423085000196853104116270128725406169223931223154151318250390625 : Int) * (1494724528854539479225 : Int) * (3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601 : Int) = (7461150621605116642405127278044860209067521654599354924157551961024708771910253758642163286042840322265625 : Int) * 2816223595343602255512631169972463073856166150526785349933524402646770714645717982582079021712481 * 1295438449931466155534521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P05LogP4 * (q11EdgeS005G025082P05LogY ^ 2)) = N3.frac (7461150621605116642405127278044860209067521654599354924157551961024708771910253758642163286042840322265625) (3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7461150621605116642405127278044860209067521654599354924157551961024708771910253758642163286042840322265625 : Int) * 3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601 = (7461150621605116642405127278044860209067521654599354924157551961024708771910253758642163286042840322265625 : Int) * 3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P05LogP4 * (q11EdgeS005G025082P05LogY ^ 2)) = q11EdgeS005G025082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 4 q11EdgeS005G025082P05LogP4 q11EdgeS005G025082P05LogP5 q11EdgeS005G025082P05LogP4_exact hBridge19
theorem q11EdgeS005G025082P05LogP6_exact : (q11EdgeS005G025082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P05LogP6 := by
  have hBridge1 : q11EdgeS005G025082P05LogP6 = N3.frac (11152364847591462342309670064651786454474729244545284395698615735488666040055945839052110993976986546060317698778698359619140625) (4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121) := by simp only [q11EdgeS005G025082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P05LogP5 = N3.frac (7461150621605116642405127278044860209067521654599354924157551961024708771910253758642163286042840322265625) (3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601) := by simp only [q11EdgeS005G025082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge10 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge9.trans hBridge8
  have hInt11 : (3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7461150621605116642405127278044860209067521654599354924157551961024708771910253758642163286042840322265625 : Int) * (1494724528854539479225 : Int) * (4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121 : Int) = (11152364847591462342309670064651786454474729244545284395698615735488666040055945839052110993976986546060317698778698359619140625 : Int) * 3648244329012336693434496371936518668152273088013854388646814866627021462403147225812341108695883650610410653345332056601 * 1295438449931466155534521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P05LogP5 * (q11EdgeS005G025082P05LogY ^ 2)) = N3.frac (11152364847591462342309670064651786454474729244545284395698615735488666040055945839052110993976986546060317698778698359619140625) (4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11152364847591462342309670064651786454474729244545284395698615735488666040055945839052110993976986546060317698778698359619140625 : Int) * 4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121 = (11152364847591462342309670064651786454474729244545284395698615735488666040055945839052110993976986546060317698778698359619140625 : Int) * 4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P05LogP5 * (q11EdgeS005G025082P05LogY ^ 2)) = q11EdgeS005G025082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05LogY ^ 2) 5 q11EdgeS005G025082P05LogP5 q11EdgeS005G025082P05LogP6 q11EdgeS005G025082P05LogP5_exact hBridge19
def q11EdgeS005G025082P05LogPositive : QI := ⟨((74725551663 : Rat) / 1099511627776), ((74725551665 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P05LogPositive_exact : logPos q11EdgeS005G025082P05LogArgument q11EdgeS005G025082P05LogK = q11EdgeS005G025082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P05LogArgument q11EdgeS005G025082P05LogK q11EdgeS005G025082P05LogDown q11EdgeS005G025082P05LogUp q11EdgeS005G025082P05LogY q11EdgeS005G025082P05LogH0 q11EdgeS005G025082P05LogP6 q11EdgeS005G025082P05LogPositive
    q11EdgeS005G025082P05LogDown_exact q11EdgeS005G025082P05LogUp_exact q11EdgeS005G025082P05LogY_exact q11EdgeS005G025082P05LogH0_exact q11EdgeS005G025082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P05LogDown = N3.frac (588417481323) (549755813888) := by simp only [q11EdgeS005G025082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P05LogUp = N3.frac (1176834962647) (1099511627776) := by simp only [q11EdgeS005G025082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P05LogY = N3.frac (38661667435) (1138173295211) := by simp only [q11EdgeS005G025082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P05LogH0 = N3.frac (2529206383278577765383897411397270199713062043298888192574368883432654422823745964636223445038441961205969377425678910109468) (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493) := by simp only [q11EdgeS005G025082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P05LogP6 = N3.frac (11152364847591462342309670064651786454474729244545284395698615735488666040055945839052110993976986546060317698778698359619140625) (4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121) := by simp only [q11EdgeS005G025082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (588417481323 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1138173295211 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1138173295211 ≤ (38661667435 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G025082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (38661667435 : Int) * (2529206383278577765383897411397270199713062043298888192574368883432654422823745964636223445038441961205969377425678910109468 : Int) * (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 : Int) = (97783336064795518525057696823598639128142437143543185606558486276285566514493540105688941586426243894694359606825594451745511260774580 : Int) * 1138173295211 * 2528233320005549328550105985752007437029525249993601091332242702572525873445381027487952388326247369873014582768315115224493 := by decide +kernel
  have hBridge21 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0) = N3.frac (97783336064795518525057696823598639128142437143543185606558486276285566514493540105688941586426243894694359606825594451745511260774580) (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (97783336064795518525057696823598639128142437143543185606558486276285566514493540105688941586426243894694359606825594451745511260774580 : Int) * (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 : Int) = (195566672129591037050115393647197278256284874287086371213116972552571133028987080211377883172852487789388719213651188903491022521549160 : Int) * 1 * 2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) = N3.frac (195566672129591037050115393647197278256284874287086371213116972552571133028987080211377883172852487789388719213651188903491022521549160) (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5379093469920394052938384095336876745356924021403818930919206006819041869162050937244121815681764678147550725369424784162447907321515637725385887323233973531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38661667435 : Int) * (11152364847591462342309670064651786454474729244545284395698615735488666040055945839052110993976986546060317698778698359619140625 : Int) * (5379093469920394052938384095336876745356924021403818930919206006819041869162050937244121815681764678147550725369424784162447907321515637725385887323233973531 : Int) = (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875 : Int) * 1138173295211 * 4726075978547003267604311877544418171571185728094506682562135757014428303233038484936470676339466711385038470145428659843721302646176075381423121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) = N3.frac (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875) (5379093469920394052938384095336876745356924021403818930919206006819041869162050937244121815681764678147550725369424784162447907321515637725385887323233973531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1138173295211 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (38661667435 : Int) * (38661667435 : Int) * (1295438449931466155534521 : Int) = (1494724528854539479225 : Int) * 1138173295211 * 1138173295211 := by decide +kernel
  have hBridge36 : (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) = N3.frac (1494724528854539479225) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G025082P05LogY ^ 2) = (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogY) := pow_two q11EdgeS005G025082P05LogY
  have hBridge38 : (q11EdgeS005G025082P05LogY ^ 2) = N3.frac (1494724528854539479225) (1295438449931466155534521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1295438449931466155534521 - (1494724528854539479225 : Int) * 1) * (1295438449931466155534521 : Int) = (1293943725402611616055296 : Int) * 1 * 1295438449931466155534521 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2)) = N3.frac (1293943725402611616055296) (1295438449931466155534521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5379093469920394052938384095336876745356924021403818930919206006819041869162050937244121815681764678147550725369424784162447907321515637725385887323233973531 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1295438449931466155534521 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5372886874035489870259634047295032576012827318668966887746348585943864571922283687821117674028489048518519438517201142268040205763961022170568579708989997056 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1293943725402611616055296 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875 : Int) * 1295438449931466155534521 * (5372886874035489870259634047295032576012827318668966887746348585943864571922283687821117674028489048518519438517201142268040205763961022170568579708989997056 : Int) = (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875 : Int) * 5379093469920394052938384095336876745356924021403818930919206006819041869162050937244121815681764678147550725369424784162447907321515637725385887323233973531 * (1293943725402611616055296 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))) = N3.frac (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875) (5372886874035489870259634047295032576012827318668966887746348585943864571922283687821117674028489048518519438517201142268040205763961022170568579708989997056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5372886874035489870259634047295032576012827318668966887746348585943864571922283687821117674028489048518519438517201142268040205763961022170568579708989997056 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875 : Int) * (2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528 : Int) = (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875 : Int) * 1 * 5372886874035489870259634047295032576012827318668966887746348585943864571922283687821117674028489048518519438517201142268040205763961022170568579708989997056 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2)))) = N3.frac (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875) (2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G025082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G025082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G025082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G025082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1176834962647 : Int) * 549755813888 - (588417481323 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G025082P05LogUp - q11EdgeS005G025082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1176834962646 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (588417481323 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1176834962646 : Int) = (1 : Int) * 1099511627776 * (588417481323 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G025082P05LogUp - q11EdgeS005G025082P05LogDown) / q11EdgeS005G025082P05LogDown) = N3.frac (1) (1176834962646) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((195566672129591037050115393647197278256284874287086371213116972552571133028987080211377883172852487789388719213651188903491022521549160 : Int) * 2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528 - (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875 : Int) * 2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023) * (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Int) = (2008351335713921607319761307806696736354320402639745581899678345595033179173651361674031629143134073223610864712008573208802709139664054809692443173859915735 : Int) * 2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 * 2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) = N3.frac (2008351335713921607319761307806696736354320402639745581899678345595033179173651361674031629143134073223610864712008573208802709139664054809692443173859915735) (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G025082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2008351335713921607319761307806696736354320402639745581899678345595033179173651361674031629143134073223610864712008573208802709139664054809692443173859915735 : Int) * 1 + (0 : Int) * 29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808) * (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Int) = (2008351335713921607319761307806696736354320402639745581899678345595033179173651361674031629143134073223610864712008573208802709139664054809692443173859915735 : Int) * 29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) + ((q11EdgeS005G025082P05LogK : Rat) * L2.lo)) = N3.frac (2008351335713921607319761307806696736354320402639745581899678345595033179173651361674031629143134073223610864712008573208802709139664054809692443173859915735) (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((195566672129591037050115393647197278256284874287086371213116972552571133028987080211377883172852487789388719213651188903491022521549160 : Int) * 2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528 + (431169020851365577823702593824142316981539749664278573103994826055320733652421366823804750883845541887253312320626541641775248104248046875 : Int) * 2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023) * (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Int) = (2008351335713921616805479766536739448475777466770876555493552838209161787461537534891087769496404143347315384156610494728375580193447970928747901467316946985 : Int) * 2877567648892962728082082610726657720462073335284145510785864446797779960094885285883423739424362457890290934295669513257480351826803023 * 2686443437017744935129817023647516288006413659334483443873174292971932285961141843910558837014244524259259719258600571134020102881980511085284289854494998528 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) = N3.frac (2008351335713921616805479766536739448475777466770876555493552838209161787461537534891087769496404143347315384156610494728375580193447970928747901467316946985) (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1176834962646 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2008351335713921616805479766536739448475777466770876555493552838209161787461537534891087769496404143347315384156610494728375580193447970928747901467316946985 : Int) * 1176834962646 + (1 : Int) * 29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808) * (4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 : Int) = (286907333677004583681587652241693876219737111112870405700609766281636954651954242846829998413424712484889093010248186367085000629210787041800069106492951119 : Int) * 29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 * 1176834962646 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) + ((q11EdgeS005G025082P05LogUp - q11EdgeS005G025082P05LogDown) / q11EdgeS005G025082P05LogDown)) = N3.frac (286907333677004583681587652241693876219737111112870405700609766281636954651954242846829998413424712484889093010248186367085000629210787041800069106492951119) (4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G025082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((286907333677004583681587652241693876219737111112870405700609766281636954651954242846829998413424712484889093010248186367085000629210787041800069106492951119 : Int) * 1 + (0 : Int) * 4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544) * (4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 : Int) = (286907333677004583681587652241693876219737111112870405700609766281636954651954242846829998413424712484889093010248186367085000629210787041800069106492951119 : Int) * 4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) + ((q11EdgeS005G025082P05LogUp - q11EdgeS005G025082P05LogDown) / q11EdgeS005G025082P05LogDown)) + ((q11EdgeS005G025082P05LogK : Rat) * L2.hi)) = N3.frac (286907333677004583681587652241693876219737111112870405700609766281636954651954242846829998413424712484889093010248186367085000629210787041800069106492951119) (4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 : Nat) := by decide +kernel
  have hInt113 : (74725551663 : Int) * 29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 ≤ (2008351335713921607319761307806696736354320402639745581899678345595033179173651361674031629143134073223610864712008573208802709139664054809692443173859915735 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (2008351335713921607319761307806696736354320402639745581899678345595033179173651361674031629143134073223610864712008573208802709139664054809692443173859915735 : Int) * 1099511627776 < ((74725551663 : Int)+1) * 29550877807195194286427987260122679168070550252679317882604917222691255145572560283016147207156689766851856911844606282474221131701785621938127188399444983808 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) + ((q11EdgeS005G025082P05LogK : Rat) * L2.lo))) = N3.frac (74725551663) 1099511627776 := root129_rdn_cert (74725551663 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 : Nat) := by decide +kernel
  have hInt117 : ((74725551665 : Int)-1) * 4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 < (286907333677004583681587652241693876219737111112870405700609766281636954651954242846829998413424712484889093010248186367085000629210787041800069106492951119 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (286907333677004583681587652241693876219737111112870405700609766281636954651954242846829998413424712484889093010248186367085000629210787041800069106492951119 : Int) * 1099511627776 ≤ (74725551665 : Int) * 4221553972456456326632569608588954166867221464668473983229273888955893592224651469002306743879527109550265273120658040353460161671683660276875312628492140544 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) + ((q11EdgeS005G025082P05LogUp - q11EdgeS005G025082P05LogDown) / q11EdgeS005G025082P05LogDown)) + ((q11EdgeS005G025082P05LogK : Rat) * L2.hi))) = N3.frac (74725551665) 1099511627776 := root129_rup_cert (74725551665 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G025082P05LogPositive.lo = N3.frac (74725551663) (1099511627776) := by simp only [q11EdgeS005G025082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G025082P05LogPositive.hi = N3.frac (74725551665) (1099511627776) := by simp only [q11EdgeS005G025082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (74725551663 : Int) * 1099511627776 = (74725551663 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) + ((q11EdgeS005G025082P05LogK : Rat) * L2.lo))) = q11EdgeS005G025082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (74725551665 : Int) * 1099511627776 = (74725551665 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P05LogY * q11EdgeS005G025082P05LogP6) / ((1 : Rat) - (q11EdgeS005G025082P05LogY ^ 2))))) + ((q11EdgeS005G025082P05LogUp - q11EdgeS005G025082P05LogDown) / q11EdgeS005G025082P05LogDown)) + ((q11EdgeS005G025082P05LogK : Rat) * L2.hi))) = q11EdgeS005G025082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G025082P05LogValue : QI := ⟨((74725551663 : Rat) / 1099511627776), ((74725551665 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G025082P05LogValue_exact : logI q11EdgeS005G025082P05LogArgument = q11EdgeS005G025082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P05LogArgument q11EdgeS005G025082P05LogK q11EdgeS005G025082P05LogPositive q11EdgeS005G025082P05LogValue q11EdgeS005G025082P05LogK_exact q11EdgeS005G025082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P05LogArgument = N3.frac (453931193087004066152611826386676567353403609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (424105877927801256299703673425270928506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 424105877927801256299703673425270928506250000 < (453931193087004066152611826386676567353403609 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P05LogPositive.lo = N3.frac (74725551663) (1099511627776) := by simp only [q11EdgeS005G025082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P05LogPositive.hi = N3.frac (74725551665) (1099511627776) := by simp only [q11EdgeS005G025082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P05LogValue.lo = N3.frac (74725551663) (1099511627776) := by simp only [q11EdgeS005G025082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P05LogValue.hi = N3.frac (74725551665) (1099511627776) := by simp only [q11EdgeS005G025082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (74725551663 : Int) * 1099511627776 = (74725551663 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P05LogPositive.lo = q11EdgeS005G025082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (74725551665 : Int) * 1099511627776 = (74725551665 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P05LogPositive.hi = q11EdgeS005G025082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P05AtanMagnitude : Rat := ((14721295607689705253147 : Rat) / 15401774206825000000000)
def q11EdgeS005G025082P05AtanReduced : Rat := ((14721295607689705253147 : Rat) / 15401774206825000000000)
def q11EdgeS005G025082P05AtanRatio : Rat := ((12679859810283821012588 : Rat) / 105770983650369115759441)
def q11EdgeS005G025082P05AtanDown : Rat := ((16476226299 : Rat) / 137438953472)
def q11EdgeS005G025082P05AtanUp : Rat := ((131809810393 : Rat) / 1099511627776)
def q11EdgeS005G025082P05AtanIndex : Nat := 3
theorem q11EdgeS005G025082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P05AtanArgument = q11EdgeS005G025082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P05AtanArgument = N3.frac (-14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-14721295607689705253147 : Int) * 1 < (0 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P05AtanArgument) = N3.frac (14721295607689705253147) (15401774206825000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-14721295607689705253147) (15401774206825000000000))
  have hBridge8 : q11EdgeS005G025082P05AtanMagnitude = N3.frac (14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14721295607689705253147 : Int) * 15401774206825000000000 = (14721295607689705253147 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P05AtanArgument) = q11EdgeS005G025082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P05AtanMagnitude = q11EdgeS005G025082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P05AtanMagnitude = N3.frac (14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (14721295607689705253147 : Int) * 1 ≤ (1 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082P05AtanReduced = N3.frac (14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14721295607689705253147 : Int) * 15401774206825000000000 = (14721295607689705253147 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082P05AtanMagnitude = q11EdgeS005G025082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082P05AtanIndex_exact : atIdx q11EdgeS005G025082P05AtanReduced = q11EdgeS005G025082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P05AtanReduced = N3.frac (14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 15401774206825000000000 ≤ (14721295607689705253147 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 15401774206825000000000 ≤ (14721295607689705253147 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 15401774206825000000000 ≤ (14721295607689705253147 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G025082P05AtanIndex]
theorem q11EdgeS005G025082P05AtanRatio_exact : (q11EdgeS005G025082P05AtanReduced - (q11EdgeS005G025082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P05AtanReduced * ((q11EdgeS005G025082P05AtanIndex : Rat) / 4)) = q11EdgeS005G025082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P05AtanReduced = N3.frac (14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G025082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G025082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G025082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((14721295607689705253147 : Int) * 4 - (3 : Int) * 15401774206825000000000) * (15401774206825000000000 : Int) = (3169964952570955253147 : Int) * 15401774206825000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P05AtanReduced - ((q11EdgeS005G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (3169964952570955253147) (15401774206825000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14721295607689705253147 : Int) * (3 : Int) * (61607096827300000000000 : Int) = (44163886823069115759441 : Int) * 15401774206825000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P05AtanReduced * ((q11EdgeS005G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (44163886823069115759441) (61607096827300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 61607096827300000000000 + (44163886823069115759441 : Int) * 1) * (61607096827300000000000 : Int) = (105770983650369115759441 : Int) * 1 * 61607096827300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P05AtanReduced * ((q11EdgeS005G025082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (105770983650369115759441) (61607096827300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (105770983650369115759441 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105770983650369115759441 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3169964952570955253147 : Int) * 61607096827300000000000 * (105770983650369115759441 : Int) = (12679859810283821012588 : Int) * 15401774206825000000000 * (105770983650369115759441 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P05AtanReduced - ((q11EdgeS005G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P05AtanReduced * ((q11EdgeS005G025082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12679859810283821012588) (105770983650369115759441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P05AtanRatio = N3.frac (12679859810283821012588) (105770983650369115759441) := by simp only [q11EdgeS005G025082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (105770983650369115759441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (105770983650369115759441 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (12679859810283821012588 : Int) * 105770983650369115759441 = (12679859810283821012588 : Int) * 105770983650369115759441 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P05AtanReduced - ((q11EdgeS005G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P05AtanReduced * ((q11EdgeS005G025082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P05AtanDown_exact : rdn q11EdgeS005G025082P05AtanRatio = q11EdgeS005G025082P05AtanDown := by
  have hBridge1 : q11EdgeS005G025082P05AtanRatio = N3.frac (12679859810283821012588) (105770983650369115759441) := by simp only [q11EdgeS005G025082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (105770983650369115759441 : Nat) := by decide +kernel
  have hInt3 : (131809810392 : Int) * 105770983650369115759441 ≤ (12679859810283821012588 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12679859810283821012588 : Int) * 1099511627776 < ((131809810392 : Int)+1) * 105770983650369115759441 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P05AtanRatio) = N3.frac (131809810392) 1099511627776 := root129_rdn_cert (131809810392 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (131809810392 : Int) * 137438953472 = (16476226299 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P05AtanRatio) = q11EdgeS005G025082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P05AtanUp_exact : rup q11EdgeS005G025082P05AtanRatio = q11EdgeS005G025082P05AtanUp := by
  have hBridge1 : q11EdgeS005G025082P05AtanRatio = N3.frac (12679859810283821012588) (105770983650369115759441) := by simp only [q11EdgeS005G025082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (105770983650369115759441 : Nat) := by decide +kernel
  have hInt3 : ((131809810393 : Int)-1) * 105770983650369115759441 < (12679859810283821012588 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12679859810283821012588 : Int) * 1099511627776 ≤ (131809810393 : Int) * 105770983650369115759441 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P05AtanRatio) = N3.frac (131809810393) 1099511627776 := root129_rup_cert (131809810393 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P05AtanUp = N3.frac (131809810393) (1099511627776) := by simp only [q11EdgeS005G025082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (131809810393 : Int) * 1099511627776 = (131809810393 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P05AtanRatio) = q11EdgeS005G025082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P05AtanH0 : Rat := ((921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573 : Rat) / (385 * 2 ^ 370))
def q11EdgeS005G025082P05AtanH1 : Rat := ((48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS005G025082P05AtanH2 : Rat := ((513710393936453328157436002654017783470037338691333567913375014426053 : Rat) / (385 * 2 ^ 222))
def q11EdgeS005G025082P05AtanH3 : Rat := ((3881575419870211663322133374647248287535598871 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G025082P05AtanH4 : Rat := ((205340930948761656266015 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G025082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P05AtanP1 : Rat := ((271466033055859237401 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G025082P05AtanP2 : Rat := ((73693807103084860170429654869021277234801 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G025082P05AtanP3 : Rat := ((20005365475058148918780959596561260135023792100011985877992201 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G025082P05AtanP4 : Rat := ((5430777205346680590669748582345562819958857815129004376448402664512858776885509601 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G025082P05AtanP5 : Rat := ((1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G025082P05AtanP6 : Rat := ((400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G025082P05AtanH6_exact : hsum (-q11EdgeS005G025082P05AtanDown ^ 2) 6 0 = q11EdgeS005G025082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge8 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (-271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P05AtanH5_exact : hsum (-q11EdgeS005G025082P05AtanDown ^ 2) 5 1 = q11EdgeS005G025082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge8 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (-271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-271466033055859237401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH6)) = q11EdgeS005G025082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P05AtanDown ^ 2) 5 0 q11EdgeS005G025082P05AtanH6 q11EdgeS005G025082P05AtanH5 q11EdgeS005G025082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d8546afcdb41c00 : q11EdgeS005G025082P05AtanH4 = N3.frac (205340930948761656266015) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanH4_exact : hsum (-q11EdgeS005G025082P05AtanDown ^ 2) 4 2 = q11EdgeS005G025082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge8 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (-271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P05AtanH4 = N3.frac (205340930948761656266015) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3d8546afcdb41c00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-271466033055859237401 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-271466033055859237401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH5) = N3.frac (-271466033055859237401) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-271466033055859237401 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205340930948761656266015 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH5)) = N3.frac (205340930948761656266015) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205340930948761656266015 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205340930948761656266015 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH5)) = q11EdgeS005G025082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P05AtanDown ^ 2) 4 1 q11EdgeS005G025082P05AtanH5 q11EdgeS005G025082P05AtanH4 q11EdgeS005G025082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ffcdd28320de2ab9 : q11EdgeS005G025082P05AtanH3 = N3.frac (3881575419870211663322133374647248287535598871) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanH3_exact : hsum (-q11EdgeS005G025082P05AtanDown ^ 2) 3 3 = q11EdgeS005G025082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge8 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (-271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P05AtanH3 = N3.frac (3881575419870211663322133374647248287535598871) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ffcdd28320de2ab9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P05AtanH4 = N3.frac (205340930948761656266015) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3d8546afcdb41c00
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-271466033055859237401 : Int) * (205340930948761656266015 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-6193676438739715655450434476980476788136335 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH4) = N3.frac (-6193676438739715655450434476980476788136335) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-6193676438739715655450434476980476788136335 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3881575419870211663322133374647248287535598871 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH4)) = N3.frac (3881575419870211663322133374647248287535598871) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3881575419870211663322133374647248287535598871 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3881575419870211663322133374647248287535598871 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH4)) = q11EdgeS005G025082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P05AtanDown ^ 2) 3 2 q11EdgeS005G025082P05AtanH4 q11EdgeS005G025082P05AtanH3 q11EdgeS005G025082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_be13f5578a6ea93f : q11EdgeS005G025082P05AtanH2 = N3.frac (513710393936453328157436002654017783470037338691333567913375014426053) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanH2_exact : hsum (-q11EdgeS005G025082P05AtanDown ^ 2) 2 4 = q11EdgeS005G025082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge8 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (-271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P05AtanH2 = N3.frac (513710393936453328157436002654017783470037338691333567913375014426053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_be13f5578a6ea93f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P05AtanH3 = N3.frac (3881575419870211663322133374647248287535598871) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_ffcdd28320de2ab9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-271466033055859237401 : Int) * (3881575419870211663322133374647248287535598871 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-1053715881239297577980807554222021399495538288514490469573896574271 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH3) = N3.frac (-1053715881239297577980807554222021399495538288514490469573896574271) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-1053715881239297577980807554222021399495538288514490469573896574271 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (513710393936453328157436002654017783470037338691333567913375014426053 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH3)) = N3.frac (513710393936453328157436002654017783470037338691333567913375014426053) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (513710393936453328157436002654017783470037338691333567913375014426053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (513710393936453328157436002654017783470037338691333567913375014426053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH3)) = q11EdgeS005G025082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P05AtanDown ^ 2) 2 3 q11EdgeS005G025082P05AtanH3 q11EdgeS005G025082P05AtanH2 q11EdgeS005G025082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c60488051df9bbba : q11EdgeS005G025082P05AtanH1 = N3.frac (48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanH1_exact : hsum (-q11EdgeS005G025082P05AtanDown ^ 2) 1 5 = q11EdgeS005G025082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge8 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (-271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P05AtanH1 = N3.frac (48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c60488051df9bbba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P05AtanH2 = N3.frac (513710393936453328157436002654017783470037338691333567913375014426053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_be13f5578a6ea93f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-271466033055859237401 : Int) * (513710393936453328157436002654017783470037338691333567913375014426053 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-139454922781491709934803928457366454765779256129742364433473447238911950891715694286408253 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH2) = N3.frac (-139454922781491709934803928457366454765779256129742364433473447238911950891715694286408253) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-139454922781491709934803928457366454765779256129742364433473447238911950891715694286408253 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH2)) = N3.frac (48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH2)) = q11EdgeS005G025082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P05AtanDown ^ 2) 1 4 q11EdgeS005G025082P05AtanH2 q11EdgeS005G025082P05AtanH1 q11EdgeS005G025082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4209edf0fa9b50a : q11EdgeS005G025082P05AtanH0 = N3.frac (921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanH0_exact : hsum (-q11EdgeS005G025082P05AtanDown ^ 2) 0 6 = q11EdgeS005G025082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge8 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (-271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P05AtanH0 = N3.frac (921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d4209edf0fa9b50a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P05AtanH1 = N3.frac (48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c60488051df9bbba
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-271466033055859237401 : Int) * (48597813412204096321030062591978562636003620454197363937631709220873064172880142409678774601 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-4397551874066625537060578684215735665007048582308630390684216505433499110213449226849925775338520901196009350667 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH1) = N3.frac (-4397551874066625537060578684215735665007048582308630390684216505433499110213449226849925775338520901196009350667) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-4397551874066625537060578684215735665007048582308630390684216505433499110213449226849925775338520901196009350667 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH1)) = N3.frac (921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P05AtanDown ^ 2)) * q11EdgeS005G025082P05AtanH1)) = q11EdgeS005G025082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P05AtanDown ^ 2) 0 5 q11EdgeS005G025082P05AtanH1 q11EdgeS005G025082P05AtanH0 q11EdgeS005G025082P05AtanH1_exact hBridge33
theorem q11EdgeS005G025082P05AtanP0_exact : (q11EdgeS005G025082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5054dbfb0a2617bb : q11EdgeS005G025082P05AtanP1 = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanP1_exact : (q11EdgeS005G025082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P05AtanP1 = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5054dbfb0a2617bb
  have hBridge2 : q11EdgeS005G025082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge10 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (271466033055859237401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P05AtanP0 * (q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (271466033055859237401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (271466033055859237401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P05AtanP0 * (q11EdgeS005G025082P05AtanDown ^ 2)) = q11EdgeS005G025082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05AtanDown ^ 2) 0 q11EdgeS005G025082P05AtanP0 q11EdgeS005G025082P05AtanP1 q11EdgeS005G025082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5b1ef08c8b3b62d : q11EdgeS005G025082P05AtanP2 = N3.frac (73693807103084860170429654869021277234801) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanP2_exact : (q11EdgeS005G025082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P05AtanP2 = N3.frac (73693807103084860170429654869021277234801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a5b1ef08c8b3b62d
  have hBridge2 : q11EdgeS005G025082P05AtanP1 = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5054dbfb0a2617bb
  have hBridge3 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge10 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (271466033055859237401 : Int) * (271466033055859237401 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (73693807103084860170429654869021277234801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P05AtanP1 * (q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (73693807103084860170429654869021277234801) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73693807103084860170429654869021277234801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (73693807103084860170429654869021277234801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P05AtanP1 * (q11EdgeS005G025082P05AtanDown ^ 2)) = q11EdgeS005G025082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05AtanDown ^ 2) 1 q11EdgeS005G025082P05AtanP1 q11EdgeS005G025082P05AtanP2 q11EdgeS005G025082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ee8c77301350f97 : q11EdgeS005G025082P05AtanP3 = N3.frac (20005365475058148918780959596561260135023792100011985877992201) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanP3_exact : (q11EdgeS005G025082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P05AtanP3 = N3.frac (20005365475058148918780959596561260135023792100011985877992201) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2ee8c77301350f97
  have hBridge2 : q11EdgeS005G025082P05AtanP2 = N3.frac (73693807103084860170429654869021277234801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a5b1ef08c8b3b62d
  have hBridge3 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge10 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73693807103084860170429654869021277234801 : Int) * (271466033055859237401 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (20005365475058148918780959596561260135023792100011985877992201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P05AtanP2 * (q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (20005365475058148918780959596561260135023792100011985877992201) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20005365475058148918780959596561260135023792100011985877992201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (20005365475058148918780959596561260135023792100011985877992201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P05AtanP2 * (q11EdgeS005G025082P05AtanDown ^ 2)) = q11EdgeS005G025082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05AtanDown ^ 2) 2 q11EdgeS005G025082P05AtanP2 q11EdgeS005G025082P05AtanP3 q11EdgeS005G025082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5c4f8d12f7980d0c : q11EdgeS005G025082P05AtanP4 = N3.frac (5430777205346680590669748582345562819958857815129004376448402664512858776885509601) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanP4_exact : (q11EdgeS005G025082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P05AtanP4 = N3.frac (5430777205346680590669748582345562819958857815129004376448402664512858776885509601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5c4f8d12f7980d0c
  have hBridge2 : q11EdgeS005G025082P05AtanP3 = N3.frac (20005365475058148918780959596561260135023792100011985877992201) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2ee8c77301350f97
  have hBridge3 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge10 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20005365475058148918780959596561260135023792100011985877992201 : Int) * (271466033055859237401 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (5430777205346680590669748582345562819958857815129004376448402664512858776885509601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P05AtanP3 * (q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (5430777205346680590669748582345562819958857815129004376448402664512858776885509601) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5430777205346680590669748582345562819958857815129004376448402664512858776885509601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (5430777205346680590669748582345562819958857815129004376448402664512858776885509601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P05AtanP3 * (q11EdgeS005G025082P05AtanDown ^ 2)) = q11EdgeS005G025082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05AtanDown ^ 2) 3 q11EdgeS005G025082P05AtanP3 q11EdgeS005G025082P05AtanP4 q11EdgeS005G025082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2e7d23538f1a0b9 : q11EdgeS005G025082P05AtanP5 = N3.frac (1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanP5_exact : (q11EdgeS005G025082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P05AtanP5 = N3.frac (1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a2e7d23538f1a0b9
  have hBridge2 : q11EdgeS005G025082P05AtanP4 = N3.frac (5430777205346680590669748582345562819958857815129004376448402664512858776885509601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5c4f8d12f7980d0c
  have hBridge3 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge10 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5430777205346680590669748582345562819958857815129004376448402664512858776885509601 : Int) * (271466033055859237401 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P05AtanP4 * (q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P05AtanP4 * (q11EdgeS005G025082P05AtanDown ^ 2)) = q11EdgeS005G025082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05AtanDown ^ 2) 4 q11EdgeS005G025082P05AtanP4 q11EdgeS005G025082P05AtanP5 q11EdgeS005G025082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_238318a46e8b3971 : q11EdgeS005G025082P05AtanP6 = N3.frac (400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanP6_exact : (q11EdgeS005G025082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P05AtanP6 = N3.frac (400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_238318a46e8b3971
  have hBridge2 : q11EdgeS005G025082P05AtanP5 = N3.frac (1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a2e7d23538f1a0b9
  have hBridge3 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16476226299 : Int) * (16476226299 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (271466033055859237401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P05AtanDown ^ 2) = (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanDown) := pow_two q11EdgeS005G025082P05AtanDown
  have hBridge10 : (q11EdgeS005G025082P05AtanDown ^ 2) = N3.frac (271466033055859237401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1474271544345648842852613018378264165536748345263159061062181725426734947314606123002117005199123787001 : Int) * (271466033055859237401 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P05AtanP5 * (q11EdgeS005G025082P05AtanDown ^ 2)) = N3.frac (400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P05AtanP5 * (q11EdgeS005G025082P05AtanDown ^ 2)) = q11EdgeS005G025082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P05AtanDown ^ 2) 5 q11EdgeS005G025082P05AtanP5 q11EdgeS005G025082P05AtanP6 q11EdgeS005G025082P05AtanP5_exact hBridge19
def q11EdgeS005G025082P05AtanSeries : QI := ⟨((286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513 : Rat) / (385 * 2 ^ 481)), ((286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743 : Rat) / (385 * 2 ^ 481))⟩
def q11EdgeS005G025082P05AtanShifted : QI := ⟨((174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Rat) / (36716461181640625 * 2 ^ 481)), ((174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Rat) / (36716461181640625 * 2 ^ 481))⟩
def q11EdgeS005G025082P05AtanPositive : QI := ⟨((174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Rat) / (36716461181640625 * 2 ^ 481)), ((174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Rat) / (36716461181640625 * 2 ^ 481))⟩
def q11EdgeS005G025082P05AtanValue : QI := ⟨((-209680181401 : Rat) / 274877906944), ((-419360362801 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d600911b18382aa6 : q11EdgeS005G025082P05AtanSeries.lo = N3.frac (286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513) (((385 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a51968bd143fa7c4 : q11EdgeS005G025082P05AtanSeries.hi = N3.frac (286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743) (((385 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanSeries_exact : atser q11EdgeS005G025082P05AtanRatio = q11EdgeS005G025082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P05AtanRatio q11EdgeS005G025082P05AtanDown q11EdgeS005G025082P05AtanUp q11EdgeS005G025082P05AtanH0 q11EdgeS005G025082P05AtanP6 q11EdgeS005G025082P05AtanSeries
    q11EdgeS005G025082P05AtanDown_exact q11EdgeS005G025082P05AtanUp_exact q11EdgeS005G025082P05AtanH0_exact q11EdgeS005G025082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P05AtanDown = N3.frac (16476226299) (137438953472) := by simp only [q11EdgeS005G025082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P05AtanUp = N3.frac (131809810393) (1099511627776) := by simp only [q11EdgeS005G025082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P05AtanH0 = N3.frac (921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d4209edf0fa9b50a
  have hBridge7 : q11EdgeS005G025082P05AtanP6 = N3.frac (400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_238318a46e8b3971
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (16476226299 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16476226299 : Int) * (921491875958689386226088251794012494007582039499307395436958176111424586950969783524278767347872692582114035587573 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (15182708680985403902910443614103442584502303104598545300983602897810127333876780570857058731584322539225369490164992180182327 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanH0) = N3.frac (15182708680985403902910443614103442584502303104598545300983602897810127333876780570857058731584322539225369490164992180182327) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16476226299 : Int) * (400214647790648556369381757697588519091091023048912519762203955137787632513575912623244564862829970152095443928275016824401 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (6594027105173305990719591674547853647129097490561307621456382031843032759497126926096028178301770481785339983209124701906863221121899 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanP6) = N3.frac (6594027105173305990719591674547853647129097490561307621456382031843032759497126926096028178301770481785339983209124701906863221121899) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6594027105173305990719591674547853647129097490561307621456382031843032759497126926096028178301770481785339983209124701906863221121899 : Int) * 1 * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (507232854244100460824583974965219511317622883889331355496644771680233289192086686622771398330905421675795383323778823223604863163223 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanP6) / (13 : Rat)) = N3.frac (507232854244100460824583974965219511317622883889331355496644771680233289192086686622771398330905421675795383323778823223604863163223) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((15182708680985403902910443614103442584502303104598545300983602897810127333876780570857058731584322539225369490164992180182327 : Int) * ((1 * 2 ^ 481 : Nat) : Int) - (507232854244100460824583974965219511317622883889331355496644771680233289192086686622771398330905421675795383323778823223604863163223 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((385 * 2 ^ 481 : Nat) : Int) : Int) = (286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanH0) - ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanP6) / (13 : Rat))) = N3.frac (286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513) (((385 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((15182708680985403902910443614103442584502303104598545300983602897810127333876780570857058731584322539225369490164992180182327 : Int) * ((1 * 2 ^ 481 : Nat) : Int) + (507232854244100460824583974965219511317622883889331355496644771680233289192086686622771398330905421675795383323778823223604863163223 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((385 * 2 ^ 481 : Nat) : Int) : Int) = (286793258377233172879667686837403324490370712387095214076402729070991162247936188702684728361608675894012142602099675278836530320526858672948043223 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((1 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanH0) + ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanP6) / (13 : Rat))) = N3.frac (286793258377233172879667686837403324490370712387095214076402729070991162247936188702684728361608675894012142602099675278836530320526858672948043223) (((385 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((131809810393 : Int) * 137438953472 - (16476226299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P05AtanUp - q11EdgeS005G025082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((286793258377233172879667686837403324490370712387095214076402729070991162247936188702684728361608675894012142602099675278836530320526858672948043223 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 481 : Nat) : Int)) * (((385 * 2 ^ 481 : Nat) : Int) : Int) = (286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743 : Int) * ((385 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanH0) + ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P05AtanUp - q11EdgeS005G025082P05AtanDown)) = N3.frac (286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743) (((385 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082P05AtanSeries.lo = N3.frac (286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513) (((385 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d600911b18382aa6
  have hBridge52 : q11EdgeS005G025082P05AtanSeries.hi = N3.frac (286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743) (((385 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a51968bd143fa7c4
  have hInt53 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513 : Int) * ((385 * 2 ^ 481 : Nat) : Int) = (286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513 : Int) * ((385 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanH0) - ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanP6) / (13 : Rat))) = q11EdgeS005G025082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743 : Int) * ((385 * 2 ^ 481 : Nat) : Int) = (286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743 : Int) * ((385 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanH0) + ((q11EdgeS005G025082P05AtanDown * q11EdgeS005G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P05AtanUp - q11EdgeS005G025082P05AtanDown)) = q11EdgeS005G025082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5fed36003235dbda : q11EdgeS005G025082P05AtanShifted.lo = N3.frac (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd57322314cd13db : q11EdgeS005G025082P05AtanShifted.hi = N3.frac (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanShifted_exact : atanS q11EdgeS005G025082P05AtanReduced = q11EdgeS005G025082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P05AtanReduced q11EdgeS005G025082P05AtanRatio q11EdgeS005G025082P05AtanIndex q11EdgeS005G025082P05AtanSeries q11EdgeS005G025082P05AtanShifted
    q11EdgeS005G025082P05AtanIndex_exact q11EdgeS005G025082P05AtanRatio_exact q11EdgeS005G025082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P05AtanSeries.lo = N3.frac (286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513) (((385 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d600911b18382aa6
  have hBridge9 : q11EdgeS005G025082P05AtanSeries.hi = N3.frac (286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743) (((385 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a51968bd143fa7c4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 481 : Nat) : Int) + (286793258376842603581899729482568394829647493363380644455807943927258745773742409070006821612909141917297345427409312833677220626644682928312361513 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) = (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Int) * 1000000000000000000000 * ((385 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G025082P05AtanSeries.lo) = N3.frac (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 481 : Nat) : Int) + (286793258379419367480088066937883712506283851025580775981595052924181581987659205311463308052863234913737134576637906300855377808842568216909110743 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) = (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Int) * 1000000000000000000000 * ((385 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G025082P05AtanSeries.hi) = N3.frac (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082P05AtanShifted.lo = N3.frac (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5fed36003235dbda
  have hBridge21 : q11EdgeS005G025082P05AtanShifted.hi = N3.frac (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bd57322314cd13db
  have hInt22 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) = (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G025082P05AtanSeries.lo) = q11EdgeS005G025082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) = (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G025082P05AtanSeries.hi) = q11EdgeS005G025082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9aa92255cb53f863 : q11EdgeS005G025082P05AtanPositive.lo = N3.frac (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e085d437b959d557 : q11EdgeS005G025082P05AtanPositive.hi = N3.frac (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P05AtanPositive_exact : atanP q11EdgeS005G025082P05AtanMagnitude = q11EdgeS005G025082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P05AtanMagnitude q11EdgeS005G025082P05AtanReduced q11EdgeS005G025082P05AtanShifted q11EdgeS005G025082P05AtanPositive
    q11EdgeS005G025082P05AtanReduced_exact q11EdgeS005G025082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P05AtanMagnitude = N3.frac (14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (14721295607689705253147 : Int) * 1 ≤ (1 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P05AtanShifted.lo = N3.frac (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5fed36003235dbda
  have hBridge10 : q11EdgeS005G025082P05AtanShifted.hi = N3.frac (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bd57322314cd13db
  have hBridge11 : q11EdgeS005G025082P05AtanPositive.lo = N3.frac (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9aa92255cb53f863
  have hBridge12 : q11EdgeS005G025082P05AtanPositive.hi = N3.frac (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e085d437b959d557
  have hInt13 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt14 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt15 : (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) = (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G025082P05AtanShifted.lo = q11EdgeS005G025082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : (((36716461181640625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt19 : (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) = (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G025082P05AtanShifted.hi = q11EdgeS005G025082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G025082P05AtanValue_exact : atanI q11EdgeS005G025082P05AtanArgument = q11EdgeS005G025082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P05AtanArgument q11EdgeS005G025082P05AtanMagnitude q11EdgeS005G025082P05AtanPositive q11EdgeS005G025082P05AtanValue
    q11EdgeS005G025082P05AtanMagnitude_exact q11EdgeS005G025082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P05AtanArgument = N3.frac (-14721295607689705253147) (15401774206825000000000) := by simp only [q11EdgeS005G025082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-14721295607689705253147 : Int) * 1 < (0 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P05AtanPositive.lo = N3.frac (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9aa92255cb53f863
  have hBridge10 : q11EdgeS005G025082P05AtanPositive.hi = N3.frac (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e085d437b959d557
  have hBridge11 : (-q11EdgeS005G025082P05AtanPositive.hi) = N3.frac (-174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431) (((36716461181640625 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((36716461181640625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : (-838720725604 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) ≤ (-174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4030672268706729450488306766472886303567008784368382343696004265132562140856391121788232397010506373648900195328841697238768325533921121289792510118388819820544 rfl
  have hInt14 : (-174866363675698242360895948456564808034997117046217605673178843347872763433785214997839436141826437919289481218434369910110716523273858896896971636588676308283431 : Int) * 1099511627776 < ((-838720725604 : Int)+1) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 225208446664333318973644027650940639795296647245526235324603752634847624215804406711905815469704812095691113019114660693574576751318112463862207489881611180179455 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P05AtanPositive.hi)) = N3.frac (-838720725604) 1099511627776 := root129_rdn_cert (-838720725604 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P05AtanPositive.lo) = N3.frac (-174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529) (((36716461181640625 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((36716461181640625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((-838720725602 : Int)-1) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) < (-174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44984831718391171388830351149739504060344998953529562576448226739767664695745568137384427039791819707555669425483948532280525153954108349818967775224685444202495 rfl
  have hInt19 : (-174866363675452503005752202668080365162491911173763833168256593595181984320008211986100847553221957888854641507379808077208645150367997196054472459488203669229529 : Int) * 1099511627776 ≤ (-838720725602 : Int) * ((36716461181640625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184254287214648877035301983267674022038518657076365055091851530160212521660915229696309620826923498761784343788959553858532819922897925235333032224775314555797504 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P05AtanPositive.lo)) = N3.frac (-838720725602) 1099511627776 := root129_rup_cert (-838720725602 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P05AtanValue.lo = N3.frac (-209680181401) (274877906944) := by simp only [q11EdgeS005G025082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P05AtanValue.hi = N3.frac (-419360362801) (549755813888) := by simp only [q11EdgeS005G025082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-838720725604 : Int) * 274877906944 = (-209680181401 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P05AtanPositive.hi)) = q11EdgeS005G025082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-838720725602 : Int) * 549755813888 = (-419360362801 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P05AtanPositive.lo)) = q11EdgeS005G025082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P05 : EV := ⟨⟨((66000832529 : Rat) / 549755813888), ((132001665061 : Rat) / 1099511627776)⟩, ⟨((74725551663 : Rat) / 2199023255552), ((74725551665 : Rat) / 2199023255552)⟩, ⟨((-209680181401 : Rat) / 274877906944), ((-419360362801 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G025082P05AtU_exact : edge q11EdgeS005G025082P05U q11EdgeS005G025082Y = q11EdgeS005G025082P05 := by
  refine q11Edge082_exact q11EdgeS005G025082P05U q11EdgeS005G025082Y q11EdgeS005G025082P05LogArgument q11EdgeS005G025082P05AtanArgument q11EdgeS005G025082P05LogValue q11EdgeS005G025082P05AtanValue q11EdgeS005G025082P05
    q11EdgeS005G025082P05LogArgument_exact q11EdgeS005G025082P05AtanArgument_exact q11EdgeS005G025082P05LogValue_exact q11EdgeS005G025082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P05U = N3.frac (-14721295607689705253147) (20593831064855350422500) := by simp only [q11EdgeS005G025082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (20593831064855350422500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-14721295607689705253147 : Int) * 1 < (0 : Int) * 20593831064855350422500 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P05LogValue.lo = N3.frac (74725551663) (1099511627776) := by simp only [q11EdgeS005G025082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P05LogValue.hi = N3.frac (74725551665) (1099511627776) := by simp only [q11EdgeS005G025082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (74725551663 : Int) * (2199023255552 : Int) = (74725551663 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.lo) = N3.frac (74725551663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (74725551665 : Int) * (2199023255552 : Int) = (74725551665 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.hi) = N3.frac (74725551665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P05AtanValue.lo = N3.frac (-209680181401) (274877906944) := by simp only [q11EdgeS005G025082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P05AtanValue.hi = N3.frac (-419360362801) (549755813888) := by simp only [q11EdgeS005G025082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((74725551665 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2124297703887 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2124297703887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-14721295607689705253147 : Int) * (-2124297703887 : Int) * (45286313432526123538051728670720000 : Int) = (31272414457657019210027974180882389 : Int) * 20593831064855350422500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.hi) - (1 : Rat))) = N3.frac (31272414457657019210027974180882389) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-209680181401 : Int) * (17689966184580517007051456512 : Int) = (-10092021279950965288318203125 : Int) * 8237532425942140169 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P05AtanValue.lo) = N3.frac (-10092021279950965288318203125) (17689966184580517007051456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((31272414457657019210027974180882389 : Int) * 17689966184580517007051456512 + (-10092021279950965288318203125 : Int) * 45286313432526123538051728670720000) * (45286313432526123538051728670720000 : Int) = (5436839980982548071933374180882389 : Int) * 45286313432526123538051728670720000 * 17689966184580517007051456512 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P05AtanValue.lo)) = N3.frac (5436839980982548071933374180882389) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((74725551663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2124297703889 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2124297703889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-14721295607689705253147 : Int) * (-2124297703889 : Int) * (45286313432526123538051728670720000 : Int) = (31272414457686461801243353591388683 : Int) * 20593831064855350422500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.lo) - (1 : Rat))) = N3.frac (31272414457686461801243353591388683) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-419360362801 : Int) * (35379932369161034014102913024 : Int) = (-20184042559853800032240078125 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P05AtanValue.hi) = N3.frac (-20184042559853800032240078125) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (45286313432526123538051728670720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((31272414457686461801243353591388683 : Int) * 35379932369161034014102913024 + (-20184042559853800032240078125 : Int) * 45286313432526123538051728670720000) * (45286313432526123538051728670720000 : Int) = (5436839981073597759976053591388683 : Int) * 45286313432526123538051728670720000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P05AtanValue.hi)) = N3.frac (5436839981073597759976053591388683) (45286313432526123538051728670720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (45286313432526123538051728670720000 : Nat) := by decide +kernel
  have hInt79 : (132001665058 : Int) * 45286313432526123538051728670720000 ≤ (5436839980982548071933374180882389 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5436839980982548071933374180882389 : Int) * 1099511627776 < ((132001665058 : Int)+1) * 45286313432526123538051728670720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P05AtanValue.lo))) = N3.frac (132001665058) 1099511627776 := root129_rdn_cert (132001665058 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (45286313432526123538051728670720000 : Nat) := by decide +kernel
  have hInt83 : ((132001665061 : Int)-1) * 45286313432526123538051728670720000 < (5436839981073597759976053591388683 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5436839981073597759976053591388683 : Int) * 1099511627776 ≤ (132001665061 : Int) * 45286313432526123538051728670720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P05AtanValue.hi))) = N3.frac (132001665061) 1099511627776 := root129_rup_cert (132001665061 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P05.g.lo = N3.frac (66000832529) (549755813888) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (132001665058 : Int) * 549755813888 = (66000832529 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P05AtanValue.lo))) = q11EdgeS005G025082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P05.g.hi = N3.frac (132001665061) (1099511627776) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (132001665061 : Int) * 1099511627776 = (132001665061 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P05AtanValue.hi))) = q11EdgeS005G025082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P05.l.lo = N3.frac (74725551663) (2199023255552) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (74725551663 : Int) * 2199023255552 = (74725551663 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.lo) = q11EdgeS005G025082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P05.l.hi = N3.frac (74725551665) (2199023255552) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (74725551665 : Int) * 2199023255552 = (74725551665 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P05LogValue.hi) = q11EdgeS005G025082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P05.a.lo = N3.frac (-209680181401) (274877906944) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-209680181401 : Int) * 274877906944 = (-209680181401 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P05AtanValue.lo = q11EdgeS005G025082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P05.a.hi = N3.frac (-419360362801) (549755813888) := by simp only [q11EdgeS005G025082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-419360362801 : Int) * 549755813888 = (-419360362801 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P05AtanValue.hi = q11EdgeS005G025082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P05_exact : edge (q11EdgeS005G025082X - pinnedEdge 5) q11EdgeS005G025082Y = q11EdgeS005G025082P05 := by
  rw [q11EdgeS005G025082P05U_exact]
  exact q11EdgeS005G025082P05AtU_exact

end Li2Lean.P0.Q11Data
end
