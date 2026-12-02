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

def q11EdgeS005G025082P01U : Rat := ((-4424380075262030041897 : Rat) / 20593831064855350422500)
def q11EdgeS005G025082P01LogArgument : Rat := ((256789787768395504494490288747406543575358609 : Rat) / 424105877927801256299703673425270928506250000)
def q11EdgeS005G025082P01AtanArgument : Rat := ((-4424380075262030041897 : Rat) / 15401774206825000000000)
theorem q11EdgeS005G025082P01U_exact : q11EdgeS005G025082X - pinnedEdge 1 = q11EdgeS005G025082P01U := by
  have hBridge1 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((6596613148117452733081 : Int) * 32 - (12 : Int) * 41187662129710700845000) * (20593831064855350422500 : Int) = (-4424380075262030041897 : Int) * 41187662129710700845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082X - pinnedEdge 1) = N3.frac (-4424380075262030041897) (20593831064855350422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082P01U = N3.frac (-4424380075262030041897) (20593831064855350422500) := by simp only [q11EdgeS005G025082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4424380075262030041897 : Int) * 20593831064855350422500 = (-4424380075262030041897 : Int) * 20593831064855350422500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G025082X - pinnedEdge 1) = q11EdgeS005G025082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G025082P01LogArgument_exact : q11EdgeS005G025082P01U ^ 2 + q11EdgeS005G025082Y ^ 2 = q11EdgeS005G025082P01LogArgument := by
  have hBridge1 : q11EdgeS005G025082P01U = N3.frac (-4424380075262030041897) (20593831064855350422500) := by simp only [q11EdgeS005G025082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4424380075262030041897 : Int) * (-4424380075262030041897 : Int) * (424105877927801256299703673425270928506250000 : Int) = (19575139050375646617909663747406543575358609 : Int) * 20593831064855350422500 * 20593831064855350422500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P01U * q11EdgeS005G025082P01U) = N3.frac (19575139050375646617909663747406543575358609) (424105877927801256299703673425270928506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01U ^ 2) = (q11EdgeS005G025082P01U * q11EdgeS005G025082P01U) := pow_two q11EdgeS005G025082P01U
  have hBridge8 : (q11EdgeS005G025082P01U ^ 2) = N3.frac (19575139050375646617909663747406543575358609) (424105877927801256299703673425270928506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((19575139050375646617909663747406543575358609 : Int) * 67856940468448201007952587748043348561 + (37954343794883177260252900000000000000 : Int) * 424105877927801256299703673425270928506250000) * (424105877927801256299703673425270928506250000 : Int) = (256789787768395504494490288747406543575358609 : Int) * 424105877927801256299703673425270928506250000 * 67856940468448201007952587748043348561 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G025082P01U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = N3.frac (256789787768395504494490288747406543575358609) (424105877927801256299703673425270928506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G025082P01LogArgument = N3.frac (256789787768395504494490288747406543575358609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (256789787768395504494490288747406543575358609 : Int) * 424105877927801256299703673425270928506250000 = (256789787768395504494490288747406543575358609 : Int) * 424105877927801256299703673425270928506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G025082P01U ^ 2) + (q11EdgeS005G025082Y ^ 2)) = q11EdgeS005G025082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G025082P01AtanArgument_exact : q11EdgeS005G025082P01U / q11EdgeS005G025082Y = q11EdgeS005G025082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G025082P01U = N3.frac (-4424380075262030041897) (20593831064855350422500) := by simp only [q11EdgeS005G025082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6160709682730000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4424380075262030041897 : Int) * 8237532425942140169 * (15401774206825000000000 : Int) = (-4424380075262030041897 : Int) * 20593831064855350422500 * (6160709682730000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P01U / q11EdgeS005G025082Y) = N3.frac (-4424380075262030041897) (15401774206825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G025082P01AtanArgument = N3.frac (-4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4424380075262030041897 : Int) * 15401774206825000000000 = (-4424380075262030041897 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P01U / q11EdgeS005G025082Y) = q11EdgeS005G025082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G025082P01LogK : Int := -1
def q11EdgeS005G025082P01LogDown : Rat := ((1331475804697 : Rat) / 1099511627776)
def q11EdgeS005G025082P01LogUp : Rat := ((665737902349 : Rat) / 549755813888)
def q11EdgeS005G025082P01LogY : Rat := ((231964176921 : Rat) / 2430987432473)
theorem q11EdgeS005G025082P01LogK_exact : logRed q11EdgeS005G025082P01LogArgument = q11EdgeS005G025082P01LogK := by
  have hBridge1 : q11EdgeS005G025082P01LogArgument = N3.frac (256789787768395504494490288747406543575358609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (424105877927801256299703673425270928506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (120972009799370761729533605569741148639618289 : Int) * 256789787768395504494490288747406543575358609 + (-73246748840356799734002987198425684184211208 : Int) * 424105877927801256299703673425270928506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G025082P01LogArgument.num = (256789787768395504494490288747406543575358609 : Int) ∧ q11EdgeS005G025082P01LogArgument.den = (424105877927801256299703673425270928506250000 : Nat) := N3.canonical hInt2 (120972009799370761729533605569741148639618289) (-73246748840356799734002987198425684184211208) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 256789787768395504494490288747406543575358609 := by decide +kernel
  have hInt6 : (256789787768395504494490288747406543575358609 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 256789787768395504494490288747406543575358609 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 148 ≤ 424105877927801256299703673425270928506250000 := by decide +kernel
  have hInt9 : (424105877927801256299703673425270928506250000 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 424105877927801256299703673425270928506250000 = 148 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (212052938963900628149851836712635464253125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (256789787768395504494490288747406543575358609 : Int) * 2 * (212052938963900628149851836712635464253125000 : Int) = (256789787768395504494490288747406543575358609 : Int) * 424105877927801256299703673425270928506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082P01LogArgument / pow2z (-1 : Int)) = N3.frac (256789787768395504494490288747406543575358609) (212052938963900628149851836712635464253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (212052938963900628149851836712635464253125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (256789787768395504494490288747406543575358609 : Int) * 3 ≤ (4 : Int) * 212052938963900628149851836712635464253125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (212052938963900628149851836712635464253125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 212052938963900628149851836712635464253125000 ≤ (256789787768395504494490288747406543575358609 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G025082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (147 : Int) - 148 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G025082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G025082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 256789787768395504494490288747406543575358609 : Int) - (Nat.log2 424105877927801256299703673425270928506250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G025082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G025082P01LogDown_exact : rdn (q11EdgeS005G025082P01LogArgument / pow2z q11EdgeS005G025082P01LogK) = q11EdgeS005G025082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G025082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G025082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G025082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G025082P01LogArgument = N3.frac (256789787768395504494490288747406543575358609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (212052938963900628149851836712635464253125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (256789787768395504494490288747406543575358609 : Int) * 2 * (212052938963900628149851836712635464253125000 : Int) = (256789787768395504494490288747406543575358609 : Int) * 424105877927801256299703673425270928506250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P01LogArgument / pow2z q11EdgeS005G025082P01LogK) = N3.frac (256789787768395504494490288747406543575358609) (212052938963900628149851836712635464253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (212052938963900628149851836712635464253125000 : Nat) := by decide +kernel
  have hInt18 : (1331475804697 : Int) * 212052938963900628149851836712635464253125000 ≤ (256789787768395504494490288747406543575358609 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (256789787768395504494490288747406543575358609 : Int) * 1099511627776 < ((1331475804697 : Int)+1) * 212052938963900628149851836712635464253125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G025082P01LogArgument / pow2z q11EdgeS005G025082P01LogK)) = N3.frac (1331475804697) 1099511627776 := root129_rdn_cert (1331475804697 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P01LogDown = N3.frac (1331475804697) (1099511627776) := by simp only [q11EdgeS005G025082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1331475804697 : Int) * 1099511627776 = (1331475804697 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G025082P01LogArgument / pow2z q11EdgeS005G025082P01LogK)) = q11EdgeS005G025082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G025082P01LogUp_exact : rup (q11EdgeS005G025082P01LogArgument / pow2z q11EdgeS005G025082P01LogK) = q11EdgeS005G025082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G025082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G025082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G025082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G025082P01LogArgument = N3.frac (256789787768395504494490288747406543575358609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (424105877927801256299703673425270928506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (212052938963900628149851836712635464253125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (256789787768395504494490288747406543575358609 : Int) * 2 * (212052938963900628149851836712635464253125000 : Int) = (256789787768395504494490288747406543575358609 : Int) * 424105877927801256299703673425270928506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G025082P01LogArgument / pow2z q11EdgeS005G025082P01LogK) = N3.frac (256789787768395504494490288747406543575358609) (212052938963900628149851836712635464253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (212052938963900628149851836712635464253125000 : Nat) := by decide +kernel
  have hInt25 : ((1331475804698 : Int)-1) * 212052938963900628149851836712635464253125000 < (256789787768395504494490288747406543575358609 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (256789787768395504494490288747406543575358609 : Int) * 1099511627776 ≤ (1331475804698 : Int) * 212052938963900628149851836712635464253125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G025082P01LogArgument / pow2z q11EdgeS005G025082P01LogK)) = N3.frac (1331475804698) 1099511627776 := root129_rup_cert (1331475804698 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G025082P01LogUp = N3.frac (665737902349) (549755813888) := by simp only [q11EdgeS005G025082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1331475804698 : Int) * 549755813888 = (665737902349 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G025082P01LogArgument / pow2z q11EdgeS005G025082P01LogK)) = q11EdgeS005G025082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G025082P01LogY_exact : logCoordinate q11EdgeS005G025082P01LogDown = q11EdgeS005G025082P01LogY := by
  have hBridge1 : q11EdgeS005G025082P01LogDown = N3.frac (1331475804697) (1099511627776) := by simp only [q11EdgeS005G025082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1331475804697 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (231964176921 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G025082P01LogDown - (1 : Rat)) = N3.frac (231964176921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1331475804697 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2430987432473 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G025082P01LogDown + (1 : Rat)) = N3.frac (2430987432473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (231964176921 : Int) * 1099511627776 * (2430987432473 : Int) = (231964176921 : Int) * 1099511627776 * (2430987432473 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G025082P01LogDown - (1 : Rat)) / (q11EdgeS005G025082P01LogDown + (1 : Rat))) = N3.frac (231964176921) (2430987432473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G025082P01LogDown = ((q11EdgeS005G025082P01LogDown - (1 : Rat)) / (q11EdgeS005G025082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G025082P01LogDown = N3.frac (231964176921) (2430987432473) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (231964176921 : Int) * 2430987432473 = (231964176921 : Int) * 2430987432473 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G025082P01LogDown = q11EdgeS005G025082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G025082P01LogH0 : Rat := ((2783627823722606521581655278143560113520004078253466269181331676133890538141841398486605200428272623046947169305528684421495628 : Rat) / 2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865)
def q11EdgeS005G025082P01LogH1 : Rat := ((472176064891081324643489863287236208824159403623200985885502913857722272726076792812061629288980383329 : Rat) / 1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555)
def q11EdgeS005G025082P01LogH2 : Rat := ((15996402545652206038647341252867426959262530852426992459829272089262740767328 : Rat) / 79461546201497855918563469135847765946745629600344051896110996702509449613265)
def q11EdgeS005G025082P01LogH3 : Rat := ((386910890522577580570737383252392851016186064040535 : Rat) / 2689190571046243116688827433256379560663090687990957)
def q11EdgeS005G025082P01LogH4 : Rat := ((65490965279630088985215188 : Rat) / 585060289787325204754677171)
def q11EdgeS005G025082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P01LogP1 : Rat := ((53807379374636989040241 : Rat) / 5909699896841668734895729)
def q11EdgeS005G025082P01LogP2 : Rat := ((2895234075166110053767061033815655150317338081 : Rat) / 34924552870730430086867888743589344943676502441441)
def q11EdgeS005G025082P01LogP3 : Rat := ((155784958260839148105692890567330060567991510034505411064798110717521 : Rat) / 206393626497397028359905114638565625835702934026867667262625965461063505489)
def q11EdgeS005G025082P01LogP4 : Rat := ((8382380350002960600760546985378120026847097718908833794921325162683394726218237757652762561 : Rat) / 1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481)
def q11EdgeS005G025082P01LogP5 : Rat := ((451033919555111687482381108108579532722343046588559867252467935948121208619297162138554783107628397990673647217201 : Rat) / 7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649)
def q11EdgeS005G025082P01LogP6 : Rat := ((24268953220331395532839354220363810377094233453328218816747827966382810170872141131476349402817060858454564382281929164822109885456385441 : Rat) / 42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121)
theorem q11EdgeS005G025082P01LogH6_exact : hsum (q11EdgeS005G025082P01LogY ^ 2) 6 0 = q11EdgeS005G025082P01LogH6 := by
  have hBridge1 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge8 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G025082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G025082P01LogH5_exact : hsum (q11EdgeS005G025082P01LogY ^ 2) 5 1 = q11EdgeS005G025082P01LogH5 := by
  have hBridge1 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge8 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (53807379374636989040241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5909699896841668734895729 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH6)) = q11EdgeS005G025082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 5 0 q11EdgeS005G025082P01LogH6 q11EdgeS005G025082P01LogH5 q11EdgeS005G025082P01LogH6_exact hBridge32
theorem q11EdgeS005G025082P01LogH4_exact : hsum (q11EdgeS005G025082P01LogY ^ 2) 4 2 = q11EdgeS005G025082P01LogH4 := by
  have hBridge1 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge8 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P01LogH4 = N3.frac (65490965279630088985215188) (585060289787325204754677171) := by simp only [q11EdgeS005G025082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65006698865258356083853019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (53807379374636989040241 : Int) * (1 : Int) * (65006698865258356083853019 : Int) = (53807379374636989040241 : Int) * 5909699896841668734895729 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH5) = N3.frac (53807379374636989040241) (65006698865258356083853019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65006698865258356083853019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (585060289787325204754677171 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65006698865258356083853019 + (53807379374636989040241 : Int) * 9) * (585060289787325204754677171 : Int) = (65490965279630088985215188 : Int) * 9 * 65006698865258356083853019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH5)) = N3.frac (65490965279630088985215188) (585060289787325204754677171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (585060289787325204754677171 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (585060289787325204754677171 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65490965279630088985215188 : Int) * 585060289787325204754677171 = (65490965279630088985215188 : Int) * 585060289787325204754677171 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH5)) = q11EdgeS005G025082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 4 1 q11EdgeS005G025082P01LogH5 q11EdgeS005G025082P01LogH4 q11EdgeS005G025082P01LogH5_exact hBridge32
theorem q11EdgeS005G025082P01LogH3_exact : hsum (q11EdgeS005G025082P01LogY ^ 2) 3 3 = q11EdgeS005G025082P01LogH3 := by
  have hBridge1 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge8 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P01LogH3 = N3.frac (386910890522577580570737383252392851016186064040535) (2689190571046243116688827433256379560663090687990957) := by simp only [q11EdgeS005G025082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P01LogH4 = N3.frac (65490965279630088985215188) (585060289787325204754677171) := by simp only [q11EdgeS005G025082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (585060289787325204754677171 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (384170081578034730955546776179482794380441526855851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (53807379374636989040241 : Int) * (65490965279630088985215188 : Int) * (384170081578034730955546776179482794380441526855851 : Int) = (391544134934692802170086724701436662249219597812 : Int) * 5909699896841668734895729 * 585060289787325204754677171 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH4) = N3.frac (391544134934692802170086724701436662249219597812) (384170081578034730955546776179482794380441526855851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (384170081578034730955546776179482794380441526855851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2689190571046243116688827433256379560663090687990957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 384170081578034730955546776179482794380441526855851 + (391544134934692802170086724701436662249219597812 : Int) * 7) * (2689190571046243116688827433256379560663090687990957 : Int) = (386910890522577580570737383252392851016186064040535 : Int) * 7 * 384170081578034730955546776179482794380441526855851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH4)) = N3.frac (386910890522577580570737383252392851016186064040535) (2689190571046243116688827433256379560663090687990957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2689190571046243116688827433256379560663090687990957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2689190571046243116688827433256379560663090687990957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (386910890522577580570737383252392851016186064040535 : Int) * 2689190571046243116688827433256379560663090687990957 = (386910890522577580570737383252392851016186064040535 : Int) * 2689190571046243116688827433256379560663090687990957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH4)) = q11EdgeS005G025082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 3 2 q11EdgeS005G025082P01LogH4 q11EdgeS005G025082P01LogH3 q11EdgeS005G025082P01LogH4_exact hBridge32
theorem q11EdgeS005G025082P01LogH2_exact : hsum (q11EdgeS005G025082P01LogY ^ 2) 2 4 = q11EdgeS005G025082P01LogH2 := by
  have hBridge1 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge8 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P01LogH2 = N3.frac (15996402545652206038647341252867426959262530852426992459829272089262740767328) (79461546201497855918563469135847765946745629600344051896110996702509449613265) := by simp only [q11EdgeS005G025082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P01LogH3 = N3.frac (386910890522577580570737383252392851016186064040535) (2689190571046243116688827433256379560663090687990957) := by simp only [q11EdgeS005G025082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2689190571046243116688827433256379560663090687990957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15892309240299571183712693827169553189349125920068810379222199340501889922653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (53807379374636989040241 : Int) * (386910890522577580570737383252392851016186064040535 : Int) * (15892309240299571183712693827169553189349125920068810379222199340501889922653 : Int) = (20818661070526970986929485139574753982680986471636416121414549752170168935 : Int) * 5909699896841668734895729 * 2689190571046243116688827433256379560663090687990957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH3) = N3.frac (20818661070526970986929485139574753982680986471636416121414549752170168935) (15892309240299571183712693827169553189349125920068810379222199340501889922653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15892309240299571183712693827169553189349125920068810379222199340501889922653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (79461546201497855918563469135847765946745629600344051896110996702509449613265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15892309240299571183712693827169553189349125920068810379222199340501889922653 + (20818661070526970986929485139574753982680986471636416121414549752170168935 : Int) * 5) * (79461546201497855918563469135847765946745629600344051896110996702509449613265 : Int) = (15996402545652206038647341252867426959262530852426992459829272089262740767328 : Int) * 5 * 15892309240299571183712693827169553189349125920068810379222199340501889922653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH3)) = N3.frac (15996402545652206038647341252867426959262530852426992459829272089262740767328) (79461546201497855918563469135847765946745629600344051896110996702509449613265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79461546201497855918563469135847765946745629600344051896110996702509449613265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (79461546201497855918563469135847765946745629600344051896110996702509449613265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15996402545652206038647341252867426959262530852426992459829272089262740767328 : Int) * 79461546201497855918563469135847765946745629600344051896110996702509449613265 = (15996402545652206038647341252867426959262530852426992459829272089262740767328 : Int) * 79461546201497855918563469135847765946745629600344051896110996702509449613265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH3)) = q11EdgeS005G025082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 2 3 q11EdgeS005G025082P01LogH3 q11EdgeS005G025082P01LogH2 q11EdgeS005G025082P01LogH3_exact hBridge32
theorem q11EdgeS005G025082P01LogH1_exact : hsum (q11EdgeS005G025082P01LogY ^ 2) 1 5 = q11EdgeS005G025082P01LogH1 := by
  have hBridge1 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge8 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P01LogH1 = N3.frac (472176064891081324643489863287236208824159403623200985885502913857722272726076792812061629288980383329) (1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555) := by simp only [q11EdgeS005G025082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P01LogH2 = N3.frac (15996402545652206038647341252867426959262530852426992459829272089262740767328) (79461546201497855918563469135847765946745629600344051896110996702509449613265) := by simp only [q11EdgeS005G025082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (79461546201497855918563469135847765946745629600344051896110996702509449613265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (469593891389871373230430738633731947437610989614317254084132780197393056697460320764815628949150245185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (53807379374636989040241 : Int) * (15996402545652206038647341252867426959262530852426992459829272089262740767328 : Int) * (469593891389871373230430738633731947437610989614317254084132780197393056697460320764815628949150245185 : Int) = (860724500403317137686374884501420462182804669627910600456711220109738676205490682415333446610046048 : Int) * 5909699896841668734895729 * 79461546201497855918563469135847765946745629600344051896110996702509449613265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH2) = N3.frac (860724500403317137686374884501420462182804669627910600456711220109738676205490682415333446610046048) (469593891389871373230430738633731947437610989614317254084132780197393056697460320764815628949150245185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (469593891389871373230430738633731947437610989614317254084132780197393056697460320764815628949150245185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 469593891389871373230430738633731947437610989614317254084132780197393056697460320764815628949150245185 + (860724500403317137686374884501420462182804669627910600456711220109738676205490682415333446610046048 : Int) * 3) * (1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555 : Int) = (472176064891081324643489863287236208824159403623200985885502913857722272726076792812061629288980383329 : Int) * 3 * 469593891389871373230430738633731947437610989614317254084132780197393056697460320764815628949150245185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH2)) = N3.frac (472176064891081324643489863287236208824159403623200985885502913857722272726076792812061629288980383329) (1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (472176064891081324643489863287236208824159403623200985885502913857722272726076792812061629288980383329 : Int) * 1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555 = (472176064891081324643489863287236208824159403623200985885502913857722272726076792812061629288980383329 : Int) * 1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH2)) = q11EdgeS005G025082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 1 4 q11EdgeS005G025082P01LogH2 q11EdgeS005G025082P01LogH1 q11EdgeS005G025082P01LogH2_exact hBridge32
theorem q11EdgeS005G025082P01LogH0_exact : hsum (q11EdgeS005G025082P01LogY ^ 2) 0 6 = q11EdgeS005G025082P01LogH0 := by
  have hBridge1 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge6 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge8 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G025082P01LogH0 = N3.frac (2783627823722606521581655278143560113520004078253466269181331676133890538141841398486605200428272623046947169305528684421495628) (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865) := by simp only [q11EdgeS005G025082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G025082P01LogH1 = N3.frac (472176064891081324643489863287236208824159403623200985885502913857722272726076792812061629288980383329) (1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555) := by simp only [q11EdgeS005G025082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (53807379374636989040241 : Int) * (472176064891081324643489863287236208824159403623200985885502913857722272726076792812061629288980383329 : Int) * (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 : Int) = (8468852218405875267526152134135016323218393460455843449813204115574785225571782194275303092389111969385592801886738662180763 : Int) * 5909699896841668734895729 * 1408781674169614119691292215901195842312832968842951762252398340592179170092380962294446886847450735555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH1) = N3.frac (8468852218405875267526152134135016323218393460455843449813204115574785225571782194275303092389111969385592801886738662180763) (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 + (8468852218405875267526152134135016323218393460455843449813204115574785225571782194275303092389111969385592801886738662180763 : Int) * 1) * (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 : Int) = (2783627823722606521581655278143560113520004078253466269181331676133890538141841398486605200428272623046947169305528684421495628 : Int) * 1 * 2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH1)) = N3.frac (2783627823722606521581655278143560113520004078253466269181331676133890538141841398486605200428272623046947169305528684421495628) (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2783627823722606521581655278143560113520004078253466269181331676133890538141841398486605200428272623046947169305528684421495628 : Int) * 2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 = (2783627823722606521581655278143560113520004078253466269181331676133890538141841398486605200428272623046947169305528684421495628 : Int) * 2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G025082P01LogY ^ 2) * q11EdgeS005G025082P01LogH1)) = q11EdgeS005G025082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 0 5 q11EdgeS005G025082P01LogH1 q11EdgeS005G025082P01LogH0 q11EdgeS005G025082P01LogH1_exact hBridge32
theorem q11EdgeS005G025082P01LogP0_exact : (q11EdgeS005G025082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P01LogP0 := by
  have hBridge1 : q11EdgeS005G025082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G025082P01LogP1_exact : (q11EdgeS005G025082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P01LogP1 := by
  have hBridge1 : q11EdgeS005G025082P01LogP1 = N3.frac (53807379374636989040241) (5909699896841668734895729) := by simp only [q11EdgeS005G025082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge10 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (53807379374636989040241 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 1 * 5909699896841668734895729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P01LogP0 * (q11EdgeS005G025082P01LogY ^ 2)) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53807379374636989040241 : Int) * 5909699896841668734895729 = (53807379374636989040241 : Int) * 5909699896841668734895729 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P01LogP0 * (q11EdgeS005G025082P01LogY ^ 2)) = q11EdgeS005G025082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 0 q11EdgeS005G025082P01LogP0 q11EdgeS005G025082P01LogP1 q11EdgeS005G025082P01LogP0_exact hBridge19
theorem q11EdgeS005G025082P01LogP2_exact : (q11EdgeS005G025082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P01LogP2 := by
  have hBridge1 : q11EdgeS005G025082P01LogP2 = N3.frac (2895234075166110053767061033815655150317338081) (34924552870730430086867888743589344943676502441441) := by simp only [q11EdgeS005G025082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P01LogP1 = N3.frac (53807379374636989040241) (5909699896841668734895729) := by simp only [q11EdgeS005G025082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge10 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge9.trans hBridge8
  have hInt11 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34924552870730430086867888743589344943676502441441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53807379374636989040241 : Int) * (53807379374636989040241 : Int) * (34924552870730430086867888743589344943676502441441 : Int) = (2895234075166110053767061033815655150317338081 : Int) * 5909699896841668734895729 * 5909699896841668734895729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P01LogP1 * (q11EdgeS005G025082P01LogY ^ 2)) = N3.frac (2895234075166110053767061033815655150317338081) (34924552870730430086867888743589344943676502441441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34924552870730430086867888743589344943676502441441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34924552870730430086867888743589344943676502441441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2895234075166110053767061033815655150317338081 : Int) * 34924552870730430086867888743589344943676502441441 = (2895234075166110053767061033815655150317338081 : Int) * 34924552870730430086867888743589344943676502441441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P01LogP1 * (q11EdgeS005G025082P01LogY ^ 2)) = q11EdgeS005G025082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 1 q11EdgeS005G025082P01LogP1 q11EdgeS005G025082P01LogP2 q11EdgeS005G025082P01LogP1_exact hBridge19
theorem q11EdgeS005G025082P01LogP3_exact : (q11EdgeS005G025082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P01LogP3 := by
  have hBridge1 : q11EdgeS005G025082P01LogP3 = N3.frac (155784958260839148105692890567330060567991510034505411064798110717521) (206393626497397028359905114638565625835702934026867667262625965461063505489) := by simp only [q11EdgeS005G025082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P01LogP2 = N3.frac (2895234075166110053767061033815655150317338081) (34924552870730430086867888743589344943676502441441) := by simp only [q11EdgeS005G025082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge10 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge9.trans hBridge8
  have hInt11 : (34924552870730430086867888743589344943676502441441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (206393626497397028359905114638565625835702934026867667262625965461063505489 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2895234075166110053767061033815655150317338081 : Int) * (53807379374636989040241 : Int) * (206393626497397028359905114638565625835702934026867667262625965461063505489 : Int) = (155784958260839148105692890567330060567991510034505411064798110717521 : Int) * 34924552870730430086867888743589344943676502441441 * 5909699896841668734895729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P01LogP2 * (q11EdgeS005G025082P01LogY ^ 2)) = N3.frac (155784958260839148105692890567330060567991510034505411064798110717521) (206393626497397028359905114638565625835702934026867667262625965461063505489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (206393626497397028359905114638565625835702934026867667262625965461063505489 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (206393626497397028359905114638565625835702934026867667262625965461063505489 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (155784958260839148105692890567330060567991510034505411064798110717521 : Int) * 206393626497397028359905114638565625835702934026867667262625965461063505489 = (155784958260839148105692890567330060567991510034505411064798110717521 : Int) * 206393626497397028359905114638565625835702934026867667262625965461063505489 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P01LogP2 * (q11EdgeS005G025082P01LogY ^ 2)) = q11EdgeS005G025082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 2 q11EdgeS005G025082P01LogP2 q11EdgeS005G025082P01LogP3 q11EdgeS005G025082P01LogP2_exact hBridge19
theorem q11EdgeS005G025082P01LogP4_exact : (q11EdgeS005G025082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P01LogP4 := by
  have hBridge1 : q11EdgeS005G025082P01LogP4 = N3.frac (8382380350002960600760546985378120026847097718908833794921325162683394726218237757652762561) (1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481) := by simp only [q11EdgeS005G025082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P01LogP3 = N3.frac (155784958260839148105692890567330060567991510034505411064798110717521) (206393626497397028359905114638565625835702934026867667262625965461063505489) := by simp only [q11EdgeS005G025082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge10 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge9.trans hBridge8
  have hInt11 : (206393626497397028359905114638565625835702934026867667262625965461063505489 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (155784958260839148105692890567330060567991510034505411064798110717521 : Int) * (53807379374636989040241 : Int) * (1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481 : Int) = (8382380350002960600760546985378120026847097718908833794921325162683394726218237757652762561 : Int) * 206393626497397028359905114638565625835702934026867667262625965461063505489 * 5909699896841668734895729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P01LogP3 * (q11EdgeS005G025082P01LogY ^ 2)) = N3.frac (8382380350002960600760546985378120026847097718908833794921325162683394726218237757652762561) (1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8382380350002960600760546985378120026847097718908833794921325162683394726218237757652762561 : Int) * 1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481 = (8382380350002960600760546985378120026847097718908833794921325162683394726218237757652762561 : Int) * 1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P01LogP3 * (q11EdgeS005G025082P01LogY ^ 2)) = q11EdgeS005G025082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 3 q11EdgeS005G025082P01LogP3 q11EdgeS005G025082P01LogP4 q11EdgeS005G025082P01LogP3_exact hBridge19
theorem q11EdgeS005G025082P01LogP5_exact : (q11EdgeS005G025082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P01LogP5 := by
  have hBridge1 : q11EdgeS005G025082P01LogP5 = N3.frac (451033919555111687482381108108579532722343046588559867252467935948121208619297162138554783107628397990673647217201) (7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649) := by simp only [q11EdgeS005G025082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P01LogP4 = N3.frac (8382380350002960600760546985378120026847097718908833794921325162683394726218237757652762561) (1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481) := by simp only [q11EdgeS005G025082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge10 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge9.trans hBridge8
  have hInt11 : (1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8382380350002960600760546985378120026847097718908833794921325162683394726218237757652762561 : Int) * (53807379374636989040241 : Int) * (7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649 : Int) = (451033919555111687482381108108579532722343046588559867252467935948121208619297162138554783107628397990673647217201 : Int) * 1219724393220445125273846074373329733604184388608616244374370857655566381032364469519001633634156481 * 5909699896841668734895729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P01LogP4 * (q11EdgeS005G025082P01LogY ^ 2)) = N3.frac (451033919555111687482381108108579532722343046588559867252467935948121208619297162138554783107628397990673647217201) (7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (451033919555111687482381108108579532722343046588559867252467935948121208619297162138554783107628397990673647217201 : Int) * 7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649 = (451033919555111687482381108108579532722343046588559867252467935948121208619297162138554783107628397990673647217201 : Int) * 7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P01LogP4 * (q11EdgeS005G025082P01LogY ^ 2)) = q11EdgeS005G025082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 4 q11EdgeS005G025082P01LogP4 q11EdgeS005G025082P01LogP5 q11EdgeS005G025082P01LogP4_exact hBridge19
theorem q11EdgeS005G025082P01LogP6_exact : (q11EdgeS005G025082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P01LogP6 := by
  have hBridge1 : q11EdgeS005G025082P01LogP6 = N3.frac (24268953220331395532839354220363810377094233453328218816747827966382810170872141131476349402817060858454564382281929164822109885456385441) (42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121) := by simp only [q11EdgeS005G025082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G025082P01LogP5 = N3.frac (451033919555111687482381108108579532722343046588559867252467935948121208619297162138554783107628397990673647217201) (7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649) := by simp only [q11EdgeS005G025082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge8 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge10 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge9.trans hBridge8
  have hInt11 : (7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (451033919555111687482381108108579532722343046588559867252467935948121208619297162138554783107628397990673647217201 : Int) * (53807379374636989040241 : Int) * (42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121 : Int) = (24268953220331395532839354220363810377094233453328218816747827966382810170872141131476349402817060858454564382281929164822109885456385441 : Int) * 7208205120790131548867867859764740512199443337124702404497450576670950007574726276083973759313983145656004094814654404569649 * 5909699896841668734895729 := by decide +kernel
  have hBridge15 : (q11EdgeS005G025082P01LogP5 * (q11EdgeS005G025082P01LogY ^ 2)) = N3.frac (24268953220331395532839354220363810377094233453328218816747827966382810170872141131476349402817060858454564382281929164822109885456385441) (42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24268953220331395532839354220363810377094233453328218816747827966382810170872141131476349402817060858454564382281929164822109885456385441 : Int) * 42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121 = (24268953220331395532839354220363810377094233453328218816747827966382810170872141131476349402817060858454564382281929164822109885456385441 : Int) * 42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G025082P01LogP5 * (q11EdgeS005G025082P01LogY ^ 2)) = q11EdgeS005G025082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01LogY ^ 2) 5 q11EdgeS005G025082P01LogP5 q11EdgeS005G025082P01LogP6 q11EdgeS005G025082P01LogP5_exact hBridge19
def q11EdgeS005G025082P01LogPositive : QI := ⟨((-137913209227 : Rat) / 274877906944), ((-275826418453 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082P01LogPositive_exact : logPos q11EdgeS005G025082P01LogArgument q11EdgeS005G025082P01LogK = q11EdgeS005G025082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G025082P01LogArgument q11EdgeS005G025082P01LogK q11EdgeS005G025082P01LogDown q11EdgeS005G025082P01LogUp q11EdgeS005G025082P01LogY q11EdgeS005G025082P01LogH0 q11EdgeS005G025082P01LogP6 q11EdgeS005G025082P01LogPositive
    q11EdgeS005G025082P01LogDown_exact q11EdgeS005G025082P01LogUp_exact q11EdgeS005G025082P01LogY_exact q11EdgeS005G025082P01LogH0_exact q11EdgeS005G025082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P01LogDown = N3.frac (1331475804697) (1099511627776) := by simp only [q11EdgeS005G025082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P01LogUp = N3.frac (665737902349) (549755813888) := by simp only [q11EdgeS005G025082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P01LogY = N3.frac (231964176921) (2430987432473) := by simp only [q11EdgeS005G025082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G025082P01LogH0 = N3.frac (2783627823722606521581655278143560113520004078253466269181331676133890538141841398486605200428272623046947169305528684421495628) (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865) := by simp only [q11EdgeS005G025082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P01LogP6 = N3.frac (24268953220331395532839354220363810377094233453328218816747827966382810170872141131476349402817060858454564382281929164822109885456385441) (42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121) := by simp only [q11EdgeS005G025082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1331475804697 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G025082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2430987432473 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2430987432473 ≤ (231964176921 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G025082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (231964176921 : Int) * (2783627823722606521581655278143560113520004078253466269181331676133890538141841398486605200428272623046947169305528684421495628 : Int) * (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 : Int) = (645701936984208899999435489687326242609353070080628578345884230753103258073581996751268950360822495702882795269727796456588188388820001388 : Int) * 2430987432473 * 2775158971504200646314129126009425097196785684793010425731518472018315752916269616292329897335883511077561576503641945759314865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0) = N3.frac (645701936984208899999435489687326242609353070080628578345884230753103258073581996751268950360822495702882795269727796456588188388820001388) (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (645701936984208899999435489687326242609353070080628578345884230753103258073581996751268950360822495702882795269727796456588188388820001388 : Int) * (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 : Int) = (1291403873968417799998870979374652485218706140161257156691768461506206516147163993502537900721644991405765590539455592913176376777640002776 : Int) * 1 * 6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) = N3.frac (1291403873968417799998870979374652485218706140161257156691768461506206516147163993502537900721644991405765590539455592913176376777640002776) (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (103556002586163426171911132856165732550891631319900663006574381028500626501106800164663311222906810186512827371217301207338444880451222034520445469559812177346233 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (231964176921 : Int) * (24268953220331395532839354220363810377094233453328218816747827966382810170872141131476349402817060858454564382281929164822109885456385441 : Int) * (103556002586163426171911132856165732550891631319900663006574381028500626501106800164663311222906810186512827371217301207338444880451222034520445469559812177346233 : Int) = (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161 : Int) * 2430987432473 * 42598329058747028737055103073662730806355382115564375022203912259056950979157864421045530667207609891470482885059918649017969649242399863805133129121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) = N3.frac (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161) (103556002586163426171911132856165732550891631319900663006574381028500626501106800164663311222906810186512827371217301207338444880451222034520445469559812177346233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2430987432473 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (231964176921 : Int) * (231964176921 : Int) * (5909699896841668734895729 : Int) = (53807379374636989040241 : Int) * 2430987432473 * 2430987432473 := by decide +kernel
  have hBridge36 : (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) = N3.frac (53807379374636989040241) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G025082P01LogY ^ 2) = (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogY) := pow_two q11EdgeS005G025082P01LogY
  have hBridge38 : (q11EdgeS005G025082P01LogY ^ 2) = N3.frac (53807379374636989040241) (5909699896841668734895729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5909699896841668734895729 - (53807379374636989040241 : Int) * 1) * (5909699896841668734895729 : Int) = (5855892517467031745855488 : Int) * 1 * 5909699896841668734895729 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2)) = N3.frac (5855892517467031745855488) (5909699896841668734895729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (103556002586163426171911132856165732550891631319900663006574381028500626501106800164663311222906810186512827371217301207338444880451222034520445469559812177346233 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5909699896841668734895729 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (102613132860976115126578090809848011269980565481898072973257964992769814624560214208600543665837888595371497918837884887279510630736786194990743630652218357579776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5855892517467031745855488 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161 : Int) * 5909699896841668734895729 * (102613132860976115126578090809848011269980565481898072973257964992769814624560214208600543665837888595371497918837884887279510630736786194990743630652218357579776 : Int) = (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161 : Int) * 103556002586163426171911132856165732550891631319900663006574381028500626501106800164663311222906810186512827371217301207338444880451222034520445469559812177346233 * (5855892517467031745855488 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))) = N3.frac (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161) (102613132860976115126578090809848011269980565481898072973257964992769814624560214208600543665837888595371497918837884887279510630736786194990743630652218357579776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (102613132860976115126578090809848011269980565481898072973257964992769814624560214208600543665837888595371497918837884887279510630736786194990743630652218357579776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161 : Int) * (51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888 : Int) = (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161 : Int) * 1 * 102613132860976115126578090809848011269980565481898072973257964992769814624560214208600543665837888595371497918837884887279510630736786194990743630652218357579776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2)))) = N3.frac (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161) (51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G025082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G025082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G025082P01LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G025082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((665737902349 : Int) * 1099511627776 - (1331475804697 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G025082P01LogUp - q11EdgeS005G025082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1331475804697 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1331475804697 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1331475804697 : Int) = (1 : Int) * 1099511627776 * (1331475804697 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G025082P01LogUp - q11EdgeS005G025082P01LogDown) / q11EdgeS005G025082P01LogDown) = N3.frac (1) (1331475804697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1291403873968417799998870979374652485218706140161257156691768461506206516147163993502537900721644991405765590539455592913176376777640002776 : Int) * 51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888 - (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161 : Int) * 6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145) * (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) = (3781161141297630379416482923519120477884435859279350625609822368532115341208945887623202897777844520141460024038398073702460925210132779610811307849167769753660359 : Int) * 6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 * 51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) = N3.frac (3781161141297630379416482923519120477884435859279350625609822368532115341208945887623202897777844520141460024038398073702460925210132779610811307849167769753660359) (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G025082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3781161141297630379416482923519120477884435859279350625609822368532115341208945887623202897777844520141460024038398073702460925210132779610811307849167769753660359 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880) * (1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 : Int) = (-945147950832513650990346439351424574374981720941658939920707487701548394076699564333114283569784243625268675124505245941291233057986579822206050694976140646426507738766344242409 : Int) * 19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) + ((q11EdgeS005G025082P01LogK : Rat) * L2.hi)) = N3.frac (-945147950832513650990346439351424574374981720941658939920707487701548394076699564333114283569784243625268675124505245941291233057986579822206050694976140646426507738766344242409) (1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1291403873968417799998870979374652485218706140161257156691768461506206516147163993502537900721644991405765590539455592913176376777640002776 : Int) * 51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888 + (5629527758488424527630377027843858931297982494656703745889894444236493818889343586291861034802269400767778711011630494489985666962508037265292607161 : Int) * 6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145) * (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) = (3781161141301965115790519010405395868195875630656450072130708030416450559931007987863747692339289253138257771476989263309939880690890068574372439037862045061174329 : Int) * 6746376582841408099917411935060639801433222501503401495305384743123377506411732136659511946927655139485457870426146698055142774089932611145 * 51306566430488057563289045404924005634990282740949036486628982496384907312280107104300271832918944297685748959418942443639755315368393097495371815326109178789888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) = N3.frac (3781161141301965115790519010405395868195875630656450072130708030416450559931007987863747692339289253138257771476989263309939880690890068574372439037862045061174329) (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1331475804697 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((3781161141301965115790519010405395868195875630656450072130708030416450559931007987863747692339289253138257771476989263309939880690890068574372439037862045061174329 : Int) * 1331475804697 + (1 : Int) * 19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880) * (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) = (3781161141316800554786898700667788077891642938803133783911494421587058751933267068712695107296173634065938061526042119538325726784430023784267851122450415039501369 : Int) * 19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 * 1331475804697 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) + ((q11EdgeS005G025082P01LogUp - q11EdgeS005G025082P01LogDown) / q11EdgeS005G025082P01LogDown)) = N3.frac (3781161141316800554786898700667788077891642938803133783911494421587058751933267068712695107296173634065938061526042119538325726784430023784267851122450415039501369) (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G025082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((3781161141316800554786898700667788077891642938803133783911494421587058751933267068712695107296173634065938061526042119538325726784430023784267851122450415039501369 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880) * (1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 : Int) = (-945147950830685440599285724131506752283967491929677080668622439797513894930078495440578082203974139716764795372983387784088148596424085828994509607854227058057450259966471650071 : Int) * 19753028075737902161866282480895742169471258855265379047352158261108189315227841235155604655673793554609013349376292840801305796416831342535718148900552033834106880 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) + ((q11EdgeS005G025082P01LogUp - q11EdgeS005G025082P01LogDown) / q11EdgeS005G025082P01LogDown)) + ((q11EdgeS005G025082P01LogK : Rat) * L2.lo)) = N3.frac (-945147950830685440599285724131506752283967491929677080668622439797513894930078495440578082203974139716764795372983387784088148596424085828994509607854227058057450259966471650071) (1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-551652836908 : Int) * 1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 ≤ (-945147950832513650990346439351424574374981720941658939920707487701548394076699564333114283569784243625268675124505245941291233057986579822206050694976140646426507738766344242409 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-945147950832513650990346439351424574374981720941658939920707487701548394076699564333114283569784243625268675124505245941291233057986579822206050694976140646426507738766344242409 : Int) * 1099511627776 < ((-551652836908 : Int)+1) * 1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) + ((q11EdgeS005G025082P01LogK : Rat) * L2.hi))) = N3.frac (-551652836908) 1099511627776 := root129_rdn_cert (-551652836908 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-551652836906 : Int)-1) * 1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 < (-945147950830685440599285724131506752283967491929677080668622439797513894930078495440578082203974139716764795372983387784088148596424085828994509607854227058057450259966471650071 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-945147950830685440599285724131506752283967491929677080668622439797513894930078495440578082203974139716764795372983387784088148596424085828994509607854227058057450259966471650071 : Int) * 1099511627776 ≤ (-551652836906 : Int) * 1883795554708280769526127098168920723864675412680185227141586137877291614077362178340492692534808497868443808496121677475100116388018736127445044412665561088000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) + ((q11EdgeS005G025082P01LogUp - q11EdgeS005G025082P01LogDown) / q11EdgeS005G025082P01LogDown)) + ((q11EdgeS005G025082P01LogK : Rat) * L2.lo))) = N3.frac (-551652836906) 1099511627776 := root129_rup_cert (-551652836906 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G025082P01LogPositive.lo = N3.frac (-137913209227) (274877906944) := by simp only [q11EdgeS005G025082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G025082P01LogPositive.hi = N3.frac (-275826418453) (549755813888) := by simp only [q11EdgeS005G025082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-551652836908 : Int) * 274877906944 = (-137913209227 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) + ((q11EdgeS005G025082P01LogK : Rat) * L2.hi))) = q11EdgeS005G025082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-551652836906 : Int) * 549755813888 = (-275826418453 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G025082P01LogY * q11EdgeS005G025082P01LogP6) / ((1 : Rat) - (q11EdgeS005G025082P01LogY ^ 2))))) + ((q11EdgeS005G025082P01LogUp - q11EdgeS005G025082P01LogDown) / q11EdgeS005G025082P01LogDown)) + ((q11EdgeS005G025082P01LogK : Rat) * L2.lo))) = q11EdgeS005G025082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G025082P01LogValue : QI := ⟨((-137913209227 : Rat) / 274877906944), ((-275826418453 : Rat) / 549755813888)⟩
theorem q11EdgeS005G025082P01LogValue_exact : logI q11EdgeS005G025082P01LogArgument = q11EdgeS005G025082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G025082P01LogArgument q11EdgeS005G025082P01LogK q11EdgeS005G025082P01LogPositive q11EdgeS005G025082P01LogValue q11EdgeS005G025082P01LogK_exact q11EdgeS005G025082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P01LogArgument = N3.frac (256789787768395504494490288747406543575358609) (424105877927801256299703673425270928506250000) := by simp only [q11EdgeS005G025082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (424105877927801256299703673425270928506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 424105877927801256299703673425270928506250000 < (256789787768395504494490288747406543575358609 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G025082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P01LogPositive.lo = N3.frac (-137913209227) (274877906944) := by simp only [q11EdgeS005G025082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G025082P01LogPositive.hi = N3.frac (-275826418453) (549755813888) := by simp only [q11EdgeS005G025082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G025082P01LogValue.lo = N3.frac (-137913209227) (274877906944) := by simp only [q11EdgeS005G025082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G025082P01LogValue.hi = N3.frac (-275826418453) (549755813888) := by simp only [q11EdgeS005G025082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-137913209227 : Int) * 274877906944 = (-137913209227 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G025082P01LogPositive.lo = q11EdgeS005G025082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-275826418453 : Int) * 549755813888 = (-275826418453 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G025082P01LogPositive.hi = q11EdgeS005G025082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G025082P01AtanMagnitude : Rat := ((4424380075262030041897 : Rat) / 15401774206825000000000)
def q11EdgeS005G025082P01AtanReduced : Rat := ((4424380075262030041897 : Rat) / 15401774206825000000000)
def q11EdgeS005G025082P01AtanRatio : Rat := ((2295746094223120167588 : Rat) / 66031476902562030041897)
def q11EdgeS005G025082P01AtanDown : Rat := ((38227215919 : Rat) / 1099511627776)
def q11EdgeS005G025082P01AtanUp : Rat := ((2389200995 : Rat) / 68719476736)
def q11EdgeS005G025082P01AtanIndex : Nat := 1
theorem q11EdgeS005G025082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G025082P01AtanArgument = q11EdgeS005G025082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G025082P01AtanArgument = N3.frac (-4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4424380075262030041897 : Int) * 1 < (0 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G025082P01AtanArgument) = N3.frac (4424380075262030041897) (15401774206825000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4424380075262030041897) (15401774206825000000000))
  have hBridge8 : q11EdgeS005G025082P01AtanMagnitude = N3.frac (4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4424380075262030041897 : Int) * 15401774206825000000000 = (4424380075262030041897 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G025082P01AtanArgument) = q11EdgeS005G025082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G025082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G025082P01AtanMagnitude = q11EdgeS005G025082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G025082P01AtanMagnitude = N3.frac (4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4424380075262030041897 : Int) * 1 ≤ (1 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G025082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G025082P01AtanReduced = N3.frac (4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4424380075262030041897 : Int) * 15401774206825000000000 = (4424380075262030041897 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G025082P01AtanMagnitude = q11EdgeS005G025082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G025082P01AtanIndex_exact : atIdx q11EdgeS005G025082P01AtanReduced = q11EdgeS005G025082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G025082P01AtanReduced = N3.frac (4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 15401774206825000000000 ≤ (4424380075262030041897 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G025082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4424380075262030041897 : Int) * 8 < (3 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G025082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G025082P01AtanIndex]
theorem q11EdgeS005G025082P01AtanRatio_exact : (q11EdgeS005G025082P01AtanReduced - (q11EdgeS005G025082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G025082P01AtanReduced * ((q11EdgeS005G025082P01AtanIndex : Rat) / 4)) = q11EdgeS005G025082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G025082P01AtanReduced = N3.frac (4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G025082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G025082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G025082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G025082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4424380075262030041897 : Int) * 4 - (1 : Int) * 15401774206825000000000) * (15401774206825000000000 : Int) = (573936523555780041897 : Int) * 15401774206825000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G025082P01AtanReduced - ((q11EdgeS005G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (573936523555780041897) (15401774206825000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4424380075262030041897 : Int) * (1 : Int) * (61607096827300000000000 : Int) = (4424380075262030041897 : Int) * 15401774206825000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G025082P01AtanReduced * ((q11EdgeS005G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4424380075262030041897) (61607096827300000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 61607096827300000000000 + (4424380075262030041897 : Int) * 1) * (61607096827300000000000 : Int) = (66031476902562030041897 : Int) * 1 * 61607096827300000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G025082P01AtanReduced * ((q11EdgeS005G025082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (66031476902562030041897) (61607096827300000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15401774206825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (61607096827300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66031476902562030041897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66031476902562030041897 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (573936523555780041897 : Int) * 61607096827300000000000 * (66031476902562030041897 : Int) = (2295746094223120167588 : Int) * 15401774206825000000000 * (66031476902562030041897 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G025082P01AtanReduced - ((q11EdgeS005G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P01AtanReduced * ((q11EdgeS005G025082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2295746094223120167588) (66031476902562030041897) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G025082P01AtanRatio = N3.frac (2295746094223120167588) (66031476902562030041897) := by simp only [q11EdgeS005G025082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (66031476902562030041897 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (66031476902562030041897 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2295746094223120167588 : Int) * 66031476902562030041897 = (2295746094223120167588 : Int) * 66031476902562030041897 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G025082P01AtanReduced - ((q11EdgeS005G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G025082P01AtanReduced * ((q11EdgeS005G025082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G025082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G025082P01AtanDown_exact : rdn q11EdgeS005G025082P01AtanRatio = q11EdgeS005G025082P01AtanDown := by
  have hBridge1 : q11EdgeS005G025082P01AtanRatio = N3.frac (2295746094223120167588) (66031476902562030041897) := by simp only [q11EdgeS005G025082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (66031476902562030041897 : Nat) := by decide +kernel
  have hInt3 : (38227215919 : Int) * 66031476902562030041897 ≤ (2295746094223120167588 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2295746094223120167588 : Int) * 1099511627776 < ((38227215919 : Int)+1) * 66031476902562030041897 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G025082P01AtanRatio) = N3.frac (38227215919) 1099511627776 := root129_rdn_cert (38227215919 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38227215919 : Int) * 1099511627776 = (38227215919 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G025082P01AtanRatio) = q11EdgeS005G025082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G025082P01AtanUp_exact : rup q11EdgeS005G025082P01AtanRatio = q11EdgeS005G025082P01AtanUp := by
  have hBridge1 : q11EdgeS005G025082P01AtanRatio = N3.frac (2295746094223120167588) (66031476902562030041897) := by simp only [q11EdgeS005G025082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (66031476902562030041897 : Nat) := by decide +kernel
  have hInt3 : ((38227215920 : Int)-1) * 66031476902562030041897 < (2295746094223120167588 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2295746094223120167588 : Int) * 1099511627776 ≤ (38227215920 : Int) * 66031476902562030041897 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G025082P01AtanRatio) = N3.frac (38227215920) 1099511627776 := root129_rup_cert (38227215920 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G025082P01AtanUp = N3.frac (2389200995) (68719476736) := by simp only [q11EdgeS005G025082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (38227215920 : Int) * 68719476736 = (2389200995 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G025082P01AtanRatio) = q11EdgeS005G025082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G025082P01AtanH0 : Rat := ((8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G025082P01AtanH1 : Rat := ((2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G025082P01AtanH2 : Rat := ((1223368826622415310576130445926767337510733943072694532859637866709874937893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G025082P01AtanH3 : Rat := ((144552766310205193145376596656227945567922136773375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G025082P01AtanH4 : Rat := ((13285032135428660298636887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G025082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G025082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G025082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G025082P01AtanP1 : Rat := ((1461320036917847014561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G025082P01AtanP2 : Rat := ((2135456250297577761563989230530540546022721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G025082P01AtanP3 : Rat := ((3120585006521303489302747474963754419221394542838473292323840481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G025082P01AtanP4 : Rat := ((4560173396934991081674213678715701675982130450677248748967103229563746939491848243841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G025082P01AtanP5 : Rat := ((6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G025082P01AtanP6 : Rat := ((9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G025082P01AtanH6_exact : hsum (-q11EdgeS005G025082P01AtanDown ^ 2) 6 0 = q11EdgeS005G025082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge8 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (-1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G025082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G025082P01AtanH5_exact : hsum (-q11EdgeS005G025082P01AtanDown ^ 2) 5 1 = q11EdgeS005G025082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge8 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (-1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G025082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1461320036917847014561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH6)) = q11EdgeS005G025082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P01AtanDown ^ 2) 5 0 q11EdgeS005G025082P01AtanH6 q11EdgeS005G025082P01AtanH5 q11EdgeS005G025082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5db60a19fdbbd59b : q11EdgeS005G025082P01AtanH4 = N3.frac (13285032135428660298636887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanH4_exact : hsum (-q11EdgeS005G025082P01AtanDown ^ 2) 4 2 = q11EdgeS005G025082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge8 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (-1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P01AtanH4 = N3.frac (13285032135428660298636887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5db60a19fdbbd59b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G025082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1461320036917847014561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1461320036917847014561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH5) = N3.frac (-1461320036917847014561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1461320036917847014561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285032135428660298636887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH5)) = N3.frac (13285032135428660298636887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285032135428660298636887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285032135428660298636887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH5)) = q11EdgeS005G025082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P01AtanDown ^ 2) 4 1 q11EdgeS005G025082P01AtanH5 q11EdgeS005G025082P01AtanH4 q11EdgeS005G025082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f113c637f8d0ba59 : q11EdgeS005G025082P01AtanH3 = N3.frac (144552766310205193145376596656227945567922136773375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanH3_exact : hsum (-q11EdgeS005G025082P01AtanDown ^ 2) 3 3 = q11EdgeS005G025082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge8 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (-1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P01AtanH3 = N3.frac (144552766310205193145376596656227945567922136773375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f113c637f8d0ba59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P01AtanH4 = N3.frac (13285032135428660298636887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5db60a19fdbbd59b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1461320036917847014561 : Int) * (13285032135428660298636887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-19413683650599393826885968954867625430740711607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH4) = N3.frac (-19413683650599393826885968954867625430740711607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-19413683650599393826885968954867625430740711607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144552766310205193145376596656227945567922136773375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH4)) = N3.frac (144552766310205193145376596656227945567922136773375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144552766310205193145376596656227945567922136773375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144552766310205193145376596656227945567922136773375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH4)) = q11EdgeS005G025082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P01AtanDown ^ 2) 3 2 q11EdgeS005G025082P01AtanH4 q11EdgeS005G025082P01AtanH3 q11EdgeS005G025082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_902e4073cab5ac9e : q11EdgeS005G025082P01AtanH2 = N3.frac (1223368826622415310576130445926767337510733943072694532859637866709874937893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanH2_exact : hsum (-q11EdgeS005G025082P01AtanDown ^ 2) 2 4 = q11EdgeS005G025082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge8 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (-1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P01AtanH2 = N3.frac (1223368826622415310576130445926767337510733943072694532859637866709874937893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_902e4073cab5ac9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P01AtanH3 = N3.frac (144552766310205193145376596656227945567922136773375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f113c637f8d0ba59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1461320036917847014561 : Int) * (144552766310205193145376596656227945567922136773375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-211237853801005965018944417615038791542479492421881023727046157182113375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH3) = N3.frac (-211237853801005965018944417615038791542479492421881023727046157182113375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-211237853801005965018944417615038791542479492421881023727046157182113375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223368826622415310576130445926767337510733943072694532859637866709874937893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH3)) = N3.frac (1223368826622415310576130445926767337510733943072694532859637866709874937893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223368826622415310576130445926767337510733943072694532859637866709874937893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223368826622415310576130445926767337510733943072694532859637866709874937893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH3)) = q11EdgeS005G025082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P01AtanDown ^ 2) 2 3 q11EdgeS005G025082P01AtanH3 q11EdgeS005G025082P01AtanH2 q11EdgeS005G025082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4b8540dfef86b415 : q11EdgeS005G025082P01AtanH1 = N3.frac (2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanH1_exact : hsum (-q11EdgeS005G025082P01AtanDown ^ 2) 1 5 = q11EdgeS005G025082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge8 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (-1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P01AtanH1 = N3.frac (2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b8540dfef86b415
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P01AtanH2 = N3.frac (1223368826622415310576130445926767337510733943072694532859637866709874937893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_902e4073cab5ac9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1461320036917847014561 : Int) * (1223368826622415310576130445926767337510733943072694532859637866709874937893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1787733378884011125280439633997758637716390919649285744316689594310562775812542083430765341659973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH2) = N3.frac (-1787733378884011125280439633997758637716390919649285744316689594310562775812542083430765341659973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1787733378884011125280439633997758637716390919649285744316689594310562775812542083430765341659973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH2)) = N3.frac (2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH2)) = q11EdgeS005G025082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P01AtanDown ^ 2) 1 4 q11EdgeS005G025082P01AtanH2 q11EdgeS005G025082P01AtanH1 q11EdgeS005G025082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d9295319747f748 : q11EdgeS005G025082P01AtanH0 = N3.frac (8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanH0_exact : hsum (-q11EdgeS005G025082P01AtanDown ^ 2) 0 6 = q11EdgeS005G025082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge8 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (-1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G025082P01AtanH0 = N3.frac (8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d9295319747f748
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G025082P01AtanH1 = N3.frac (2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b8540dfef86b415
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1461320036917847014561 : Int) * (2465277293109767134040969630991834933728407332402284663544516367440353220500827293193090445070085307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3602559104979894863814189666285316032729575332498696545855899484360536896212713586794715556429017785269143611439541155227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH1) = N3.frac (-3602559104979894863814189666285316032729575332498696545855899484360536896212713586794715556429017785269143611439541155227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3602559104979894863814189666285316032729575332498696545855899484360536896212713586794715556429017785269143611439541155227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH1)) = N3.frac (8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G025082P01AtanDown ^ 2)) * q11EdgeS005G025082P01AtanH1)) = q11EdgeS005G025082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G025082P01AtanDown ^ 2) 0 5 q11EdgeS005G025082P01AtanH1 q11EdgeS005G025082P01AtanH0 q11EdgeS005G025082P01AtanH1_exact hBridge33
theorem q11EdgeS005G025082P01AtanP0_exact : (q11EdgeS005G025082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G025082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G025082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G025082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_080fbe0e9ac1665f : q11EdgeS005G025082P01AtanP1 = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanP1_exact : (q11EdgeS005G025082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G025082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G025082P01AtanP1 = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_080fbe0e9ac1665f
  have hBridge2 : q11EdgeS005G025082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G025082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge10 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1461320036917847014561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P01AtanP0 * (q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1461320036917847014561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1461320036917847014561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P01AtanP0 * (q11EdgeS005G025082P01AtanDown ^ 2)) = q11EdgeS005G025082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01AtanDown ^ 2) 0 q11EdgeS005G025082P01AtanP0 q11EdgeS005G025082P01AtanP1 q11EdgeS005G025082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_213599bbba0e6af6 : q11EdgeS005G025082P01AtanP2 = N3.frac (2135456250297577761563989230530540546022721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanP2_exact : (q11EdgeS005G025082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G025082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G025082P01AtanP2 = N3.frac (2135456250297577761563989230530540546022721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_213599bbba0e6af6
  have hBridge2 : q11EdgeS005G025082P01AtanP1 = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_080fbe0e9ac1665f
  have hBridge3 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge10 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1461320036917847014561 : Int) * (1461320036917847014561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2135456250297577761563989230530540546022721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P01AtanP1 * (q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (2135456250297577761563989230530540546022721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2135456250297577761563989230530540546022721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2135456250297577761563989230530540546022721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P01AtanP1 * (q11EdgeS005G025082P01AtanDown ^ 2)) = q11EdgeS005G025082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01AtanDown ^ 2) 1 q11EdgeS005G025082P01AtanP1 q11EdgeS005G025082P01AtanP2 q11EdgeS005G025082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ed323090c20a5e81 : q11EdgeS005G025082P01AtanP3 = N3.frac (3120585006521303489302747474963754419221394542838473292323840481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanP3_exact : (q11EdgeS005G025082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G025082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G025082P01AtanP3 = N3.frac (3120585006521303489302747474963754419221394542838473292323840481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed323090c20a5e81
  have hBridge2 : q11EdgeS005G025082P01AtanP2 = N3.frac (2135456250297577761563989230530540546022721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_213599bbba0e6af6
  have hBridge3 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge10 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2135456250297577761563989230530540546022721 : Int) * (1461320036917847014561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3120585006521303489302747474963754419221394542838473292323840481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P01AtanP2 * (q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (3120585006521303489302747474963754419221394542838473292323840481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3120585006521303489302747474963754419221394542838473292323840481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3120585006521303489302747474963754419221394542838473292323840481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P01AtanP2 * (q11EdgeS005G025082P01AtanDown ^ 2)) = q11EdgeS005G025082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01AtanDown ^ 2) 2 q11EdgeS005G025082P01AtanP2 q11EdgeS005G025082P01AtanP3 q11EdgeS005G025082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0a40e93e7b5a9807 : q11EdgeS005G025082P01AtanP4 = N3.frac (4560173396934991081674213678715701675982130450677248748967103229563746939491848243841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanP4_exact : (q11EdgeS005G025082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G025082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G025082P01AtanP4 = N3.frac (4560173396934991081674213678715701675982130450677248748967103229563746939491848243841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a40e93e7b5a9807
  have hBridge2 : q11EdgeS005G025082P01AtanP3 = N3.frac (3120585006521303489302747474963754419221394542838473292323840481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ed323090c20a5e81
  have hBridge3 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge10 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3120585006521303489302747474963754419221394542838473292323840481 : Int) * (1461320036917847014561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4560173396934991081674213678715701675982130450677248748967103229563746939491848243841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P01AtanP3 * (q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (4560173396934991081674213678715701675982130450677248748967103229563746939491848243841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4560173396934991081674213678715701675982130450677248748967103229563746939491848243841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4560173396934991081674213678715701675982130450677248748967103229563746939491848243841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P01AtanP3 * (q11EdgeS005G025082P01AtanDown ^ 2)) = q11EdgeS005G025082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01AtanDown ^ 2) 3 q11EdgeS005G025082P01AtanP3 q11EdgeS005G025082P01AtanP4 q11EdgeS005G025082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_647055e129d549fb : q11EdgeS005G025082P01AtanP5 = N3.frac (6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanP5_exact : (q11EdgeS005G025082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G025082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G025082P01AtanP5 = N3.frac (6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_647055e129d549fb
  have hBridge2 : q11EdgeS005G025082P01AtanP4 = N3.frac (4560173396934991081674213678715701675982130450677248748967103229563746939491848243841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0a40e93e7b5a9807
  have hBridge3 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge10 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4560173396934991081674213678715701675982130450677248748967103229563746939491848243841 : Int) * (1461320036917847014561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P01AtanP4 * (q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P01AtanP4 * (q11EdgeS005G025082P01AtanDown ^ 2)) = q11EdgeS005G025082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01AtanDown ^ 2) 4 q11EdgeS005G025082P01AtanP4 q11EdgeS005G025082P01AtanP5 q11EdgeS005G025082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6820cc8f6d21d92 : q11EdgeS005G025082P01AtanP6 = N3.frac (9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanP6_exact : (q11EdgeS005G025082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G025082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G025082P01AtanP6 = N3.frac (9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6820cc8f6d21d92
  have hBridge2 : q11EdgeS005G025082P01AtanP5 = N3.frac (6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_647055e129d549fb
  have hBridge3 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38227215919 : Int) * (38227215919 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1461320036917847014561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G025082P01AtanDown ^ 2) = (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanDown) := pow_two q11EdgeS005G025082P01AtanDown
  have hBridge10 : (q11EdgeS005G025082P01AtanDown ^ 2) = N3.frac (1461320036917847014561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6663872756760824995389116465364358749537863217514875957960124479046438773568504060245760519281532605568801 : Int) * (1461320036917847014561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G025082P01AtanP5 * (q11EdgeS005G025082P01AtanDown ^ 2)) = N3.frac (9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G025082P01AtanP5 * (q11EdgeS005G025082P01AtanDown ^ 2)) = q11EdgeS005G025082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G025082P01AtanDown ^ 2) 5 q11EdgeS005G025082P01AtanP5 q11EdgeS005G025082P01AtanP6 q11EdgeS005G025082P01AtanP5_exact hBridge19
def q11EdgeS005G025082P01AtanSeries : QI := ⟨((5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001 : Rat) / (45045 * 2 ^ 520)), ((5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G025082P01AtanShifted : QI := ⟨((4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G025082P01AtanPositive : QI := ⟨((4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G025082P01AtanValue : QI := ⟨((-153784356519 : Rat) / 549755813888), ((-76892178259 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5a6fb073a87b4355 : q11EdgeS005G025082P01AtanSeries.lo = N3.frac (5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d43a47e2e96c0459 : q11EdgeS005G025082P01AtanSeries.hi = N3.frac (5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanSeries_exact : atser q11EdgeS005G025082P01AtanRatio = q11EdgeS005G025082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G025082P01AtanRatio q11EdgeS005G025082P01AtanDown q11EdgeS005G025082P01AtanUp q11EdgeS005G025082P01AtanH0 q11EdgeS005G025082P01AtanP6 q11EdgeS005G025082P01AtanSeries
    q11EdgeS005G025082P01AtanDown_exact q11EdgeS005G025082P01AtanUp_exact q11EdgeS005G025082P01AtanH0_exact q11EdgeS005G025082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P01AtanDown = N3.frac (38227215919) (1099511627776) := by simp only [q11EdgeS005G025082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G025082P01AtanUp = N3.frac (2389200995) (68719476736) := by simp only [q11EdgeS005G025082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G025082P01AtanH0 = N3.frac (8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d9295319747f748
  have hBridge7 : q11EdgeS005G025082P01AtanP6 = N3.frac (9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c6820cc8f6d21d92
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (38227215919 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G025082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38227215919 : Int) * (8943893268466158368293945741324150828519700996820760775412378770928983473392142025804926433559248568140135347274130523392613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (341900139130146469889221387514068834691145353150786754703534869541714091452544004578358992549580002693684538170132235600717897560606347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanH0) = N3.frac (341900139130146469889221387514068834691145353150786754703534869541714091452544004578358992549580002693684538170132235600717897560606347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38227215919 : Int) * (9738050782925563740859027657911724619237790697739421258049026253904558350839631430183206658999246097884489856478739561134311361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (372258569909082523626615412819384365661271086207014521629538743295709268895881145623992214681362785042048602864778098236448620956321755759 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanP6) = N3.frac (372258569909082523626615412819384365661271086207014521629538743295709268895881145623992214681362785042048602864778098236448620956321755759) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (372258569909082523626615412819384365661271086207014521629538743295709268895881145623992214681362785042048602864778098236448620956321755759 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (372258569909082523626615412819384365661271086207014521629538743295709268895881145623992214681362785042048602864778098236448620956321755759 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanP6) / (13 : Rat)) = N3.frac (372258569909082523626615412819384365661271086207014521629538743295709268895881145623992214681362785042048602864778098236448620956321755759) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((341900139130146469889221387514068834691145353150786754703534869541714091452544004578358992549580002693684538170132235600717897560606347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (372258569909082523626615412819384365661271086207014521629538743295709268895881145623992214681362785042048602864778098236448620956321755759 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanH0) - ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanP6) / (13 : Rat))) = N3.frac (5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((341900139130146469889221387514068834691145353150786754703534869541714091452544004578358992549580002693684538170132235600717897560606347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (372258569909082523626615412819384365661271086207014521629538743295709268895881145623992214681362785042048602864778098236448620956321755759 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5373314777015484898891444199167055707992171980123786960094691318534773639666635428201905684113564277762956010853433454601221204023200981075186508919494517792871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanH0) + ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanP6) / (13 : Rat))) = N3.frac (5373314777015484898891444199167055707992171980123786960094691318534773639666635428201905684113564277762956010853433454601221204023200981075186508919494517792871) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2389200995 : Int) * 1099511627776 - (38227215919 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G025082P01AtanUp - q11EdgeS005G025082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5373314777015484898891444199167055707992171980123786960094691318534773639666635428201905684113564277762956010853433454601221204023200981075186508919494517792871 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanH0) + ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P01AtanUp - q11EdgeS005G025082P01AtanDown)) = N3.frac (5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G025082P01AtanSeries.lo = N3.frac (5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a6fb073a87b4355
  have hBridge52 : q11EdgeS005G025082P01AtanSeries.hi = N3.frac (5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d43a47e2e96c0459
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanH0) - ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanP6) / (13 : Rat))) = q11EdgeS005G025082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanH0) + ((q11EdgeS005G025082P01AtanDown * q11EdgeS005G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G025082P01AtanUp - q11EdgeS005G025082P01AtanDown)) = q11EdgeS005G025082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ecd5d252b89cce65 : q11EdgeS005G025082P01AtanShifted.lo = N3.frac (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3af7cc201d7a9126 : q11EdgeS005G025082P01AtanShifted.hi = N3.frac (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanShifted_exact : atanS q11EdgeS005G025082P01AtanReduced = q11EdgeS005G025082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G025082P01AtanReduced q11EdgeS005G025082P01AtanRatio q11EdgeS005G025082P01AtanIndex q11EdgeS005G025082P01AtanSeries q11EdgeS005G025082P01AtanShifted
    q11EdgeS005G025082P01AtanIndex_exact q11EdgeS005G025082P01AtanRatio_exact q11EdgeS005G025082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G025082P01AtanSeries.lo = N3.frac (5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a6fb073a87b4355
  have hBridge9 : q11EdgeS005G025082P01AtanSeries.hi = N3.frac (5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d43a47e2e96c0459
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5373314777015484896311692309697113819259727169285453306062082691120163004773931937162640450665107938588689963111589354259824386170288760296597565692184750383001 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G025082P01AtanSeries.lo) = N3.frac (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5373314777156104062340428069229639755208205156366232563431034944025224364912960298177042026471883466175451006694327858713584965351526435139660049731116358770791 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G025082P01AtanSeries.hi) = N3.frac (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G025082P01AtanShifted.lo = N3.frac (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecd5d252b89cce65
  have hBridge21 : q11EdgeS005G025082P01AtanShifted.hi = N3.frac (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af7cc201d7a9126
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G025082P01AtanSeries.lo) = q11EdgeS005G025082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G025082P01AtanSeries.hi) = q11EdgeS005G025082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G025082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6714114fd4215aa5 : q11EdgeS005G025082P01AtanPositive.lo = N3.frac (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_387cc3643c9e41b3 : q11EdgeS005G025082P01AtanPositive.hi = N3.frac (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G025082P01AtanPositive_exact : atanP q11EdgeS005G025082P01AtanMagnitude = q11EdgeS005G025082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G025082P01AtanMagnitude q11EdgeS005G025082P01AtanReduced q11EdgeS005G025082P01AtanShifted q11EdgeS005G025082P01AtanPositive
    q11EdgeS005G025082P01AtanReduced_exact q11EdgeS005G025082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P01AtanMagnitude = N3.frac (4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4424380075262030041897 : Int) * 1 ≤ (1 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P01AtanShifted.lo = N3.frac (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecd5d252b89cce65
  have hBridge10 : q11EdgeS005G025082P01AtanShifted.hi = N3.frac (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af7cc201d7a9126
  have hBridge11 : q11EdgeS005G025082P01AtanPositive.lo = N3.frac (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6714114fd4215aa5
  have hBridge12 : q11EdgeS005G025082P01AtanPositive.hi = N3.frac (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_387cc3643c9e41b3
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G025082P01AtanShifted.lo = q11EdgeS005G025082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G025082P01AtanShifted.hi = q11EdgeS005G025082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G025082P01AtanValue_exact : atanI q11EdgeS005G025082P01AtanArgument = q11EdgeS005G025082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G025082P01AtanArgument q11EdgeS005G025082P01AtanMagnitude q11EdgeS005G025082P01AtanPositive q11EdgeS005G025082P01AtanValue
    q11EdgeS005G025082P01AtanMagnitude_exact q11EdgeS005G025082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P01AtanArgument = N3.frac (-4424380075262030041897) (15401774206825000000000) := by simp only [q11EdgeS005G025082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (15401774206825000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4424380075262030041897 : Int) * 1 < (0 : Int) * 15401774206825000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G025082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G025082P01AtanPositive.lo = N3.frac (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6714114fd4215aa5
  have hBridge10 : q11EdgeS005G025082P01AtanPositive.hi = N3.frac (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_387cc3643c9e41b3
  have hBridge11 : (-q11EdgeS005G025082P01AtanPositive.hi) = N3.frac (-4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-307568713038 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3533541904257245849218375913599879901274960695053422720409633318964472265205584694219140620931784666714201892349812371244825360825174755648124136451144280072393453416210235392 rfl
  have hInt14 : (-4124646676106494884716914962837766072969212420473703668198226167657734499430748483010701789707940614769081103770847501381092139013356174729354238774877699132061780815936441783 : Int) * 1099511627776 < ((-307568713038 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11211446089010925204256037075760040479884903401347562623817852648624562420699271838252549509950250609171967176302781968616193771285765997360594216075199911927606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G025082P01AtanPositive.hi)) = N3.frac (-307568713038) 1099511627776 := root129_rdn_cert (-307568713038 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G025082P01AtanPositive.lo) = N3.frac (-4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-307568713036 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3533542207188409074533479475743198030831024109388766201425482986373383410132478648479543430494694227297356013958773326056265637670129344115239320326950962683924862352937189375 rfl
  have hInt19 : (-4124646676093084395983817832049620125459462272790045009708917432191729502911163639610374644274235957743303120811449830169590741734773894561455617789047502311962198419965784649 : Int) * 1099511627776 ≤ (-307568713036 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11211445786079761978940933513616722350328839987012219142802002981215651275772377883992146700387341048588813054693821013804753494440811408893479032199393229316075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G025082P01AtanPositive.lo)) = N3.frac (-307568713036) 1099511627776 := root129_rup_cert (-307568713036 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G025082P01AtanValue.lo = N3.frac (-153784356519) (549755813888) := by simp only [q11EdgeS005G025082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G025082P01AtanValue.hi = N3.frac (-76892178259) (274877906944) := by simp only [q11EdgeS005G025082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-307568713038 : Int) * 549755813888 = (-153784356519 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G025082P01AtanPositive.hi)) = q11EdgeS005G025082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-307568713036 : Int) * 274877906944 = (-76892178259 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G025082P01AtanPositive.lo)) = q11EdgeS005G025082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G025082P01 : EV := ⟨⟨((65452337301 : Rat) / 1099511627776), ((8181542163 : Rat) / 137438953472)⟩, ⟨((-137913209227 : Rat) / 549755813888), ((-275826418453 : Rat) / 1099511627776)⟩, ⟨((-153784356519 : Rat) / 549755813888), ((-76892178259 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G025082P01AtU_exact : edge q11EdgeS005G025082P01U q11EdgeS005G025082Y = q11EdgeS005G025082P01 := by
  refine q11Edge082_exact q11EdgeS005G025082P01U q11EdgeS005G025082Y q11EdgeS005G025082P01LogArgument q11EdgeS005G025082P01AtanArgument q11EdgeS005G025082P01LogValue q11EdgeS005G025082P01AtanValue q11EdgeS005G025082P01
    q11EdgeS005G025082P01LogArgument_exact q11EdgeS005G025082P01AtanArgument_exact q11EdgeS005G025082P01LogValue_exact q11EdgeS005G025082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G025082P01U = N3.frac (-4424380075262030041897) (20593831064855350422500) := by simp only [q11EdgeS005G025082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-4424380075262030041897 : Int) * 1 < (0 : Int) * 20593831064855350422500 := by decide +kernel
  have hBridge19 : q11EdgeS005G025082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (8237532425942140169 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 8237532425942140169 ≤ (6160709682730000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G025082P01LogValue.lo = N3.frac (-137913209227) (274877906944) := by simp only [q11EdgeS005G025082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G025082P01LogValue.hi = N3.frac (-275826418453) (549755813888) := by simp only [q11EdgeS005G025082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-137913209227 : Int) * (549755813888 : Int) = (-137913209227 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.lo) = N3.frac (-137913209227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-275826418453 : Int) * (1099511627776 : Int) = (-275826418453 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.hi) = N3.frac (-275826418453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G025082P01AtanValue.lo = N3.frac (-153784356519) (549755813888) := by simp only [q11EdgeS005G025082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G025082P01AtanValue.hi = N3.frac (-76892178259) (274877906944) := by simp only [q11EdgeS005G025082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-275826418453 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1375338046229 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1375338046229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4424380075262030041897 : Int) * (-1375338046229 : Int) * (22643156716263061769025864335360000 : Int) = (6085018248485396373050922992856413 : Int) * 20593831064855350422500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.hi) - (1 : Rat))) = N3.frac (6085018248485396373050922992856413) (22643156716263061769025864335360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6160709682730000000 : Int) * (-153784356519 : Int) * (35379932369161034014102913024 : Int) = (-7401724798898482009506796875 : Int) * 8237532425942140169 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G025082Y * q11EdgeS005G025082P01AtanValue.lo) = N3.frac (-7401724798898482009506796875) (35379932369161034014102913024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (35379932369161034014102913024 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (22643156716263061769025864335360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((6085018248485396373050922992856413 : Int) * 35379932369161034014102913024 + (-7401724798898482009506796875 : Int) * 22643156716263061769025864335360000) * (22643156716263061769025864335360000 : Int) = (1347914377190367886966572992856413 : Int) * 22643156716263061769025864335360000 * 35379932369161034014102913024 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P01AtanValue.lo)) = N3.frac (1347914377190367886966572992856413) (22643156716263061769025864335360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-137913209227 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-687669023115 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.lo) - (1 : Rat)) = N3.frac (-687669023115) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (20593831064855350422500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2264315671626306176902586433536000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4424380075262030041897 : Int) * (-687669023115 : Int) * (2264315671626306176902586433536000 : Int) = (608501824848982075312618502289831 : Int) * 20593831064855350422500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.lo) - (1 : Rat))) = N3.frac (608501824848982075312618502289831) (2264315671626306176902586433536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (6160709682730000000 : Int) * (-76892178259 : Int) * (17689966184580517007051456512 : Int) = (-3700862399425175732555234375 : Int) * 8237532425942140169 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G025082Y * q11EdgeS005G025082P01AtanValue.hi) = N3.frac (-3700862399425175732555234375) (17689966184580517007051456512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2264315671626306176902586433536000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (17689966184580517007051456512 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2264315671626306176902586433536000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((608501824848982075312618502289831 : Int) * 17689966184580517007051456512 + (-3700862399425175732555234375 : Int) * 2264315671626306176902586433536000) * (2264315671626306176902586433536000 : Int) = (134791437722559581545548502289831 : Int) * 2264315671626306176902586433536000 * 17689966184580517007051456512 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P01AtanValue.hi)) = N3.frac (134791437722559581545548502289831) (2264315671626306176902586433536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22643156716263061769025864335360000 : Nat) := by decide +kernel
  have hInt79 : (65452337301 : Int) * 22643156716263061769025864335360000 ≤ (1347914377190367886966572992856413 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1347914377190367886966572992856413 : Int) * 1099511627776 < ((65452337301 : Int)+1) * 22643156716263061769025864335360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P01AtanValue.lo))) = N3.frac (65452337301) 1099511627776 := root129_rdn_cert (65452337301 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2264315671626306176902586433536000 : Nat) := by decide +kernel
  have hInt83 : ((65452337304 : Int)-1) * 2264315671626306176902586433536000 < (134791437722559581545548502289831 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (134791437722559581545548502289831 : Int) * 1099511627776 ≤ (65452337304 : Int) * 2264315671626306176902586433536000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P01AtanValue.hi))) = N3.frac (65452337304) 1099511627776 := root129_rup_cert (65452337304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G025082P01.g.lo = N3.frac (65452337301) (1099511627776) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (65452337301 : Int) * 1099511627776 = (65452337301 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P01AtanValue.lo))) = q11EdgeS005G025082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G025082P01.g.hi = N3.frac (8181542163) (137438953472) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (65452337304 : Int) * 137438953472 = (8181542163 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G025082Y * q11EdgeS005G025082P01AtanValue.hi))) = q11EdgeS005G025082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G025082P01.l.lo = N3.frac (-137913209227) (549755813888) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-137913209227 : Int) * 549755813888 = (-137913209227 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.lo) = q11EdgeS005G025082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G025082P01.l.hi = N3.frac (-275826418453) (1099511627776) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-275826418453 : Int) * 1099511627776 = (-275826418453 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G025082P01LogValue.hi) = q11EdgeS005G025082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G025082P01.a.lo = N3.frac (-153784356519) (549755813888) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-153784356519 : Int) * 549755813888 = (-153784356519 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G025082P01AtanValue.lo = q11EdgeS005G025082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G025082P01.a.hi = N3.frac (-76892178259) (274877906944) := by simp only [q11EdgeS005G025082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-76892178259 : Int) * 274877906944 = (-76892178259 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G025082P01AtanValue.hi = q11EdgeS005G025082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G025082P01_exact : edge (q11EdgeS005G025082X - pinnedEdge 1) q11EdgeS005G025082Y = q11EdgeS005G025082P01 := by
  rw [q11EdgeS005G025082P01U_exact]
  exact q11EdgeS005G025082P01AtU_exact

end Li2Lean.P0.Q11Data
end
