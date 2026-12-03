/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G027.Coordinates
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

def q11EdgeS005G027082P08U : Rat := ((-15993989958593464110889 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082P08LogArgument : Rat := ((337451791795177890941241953556237271288370321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082P08AtanArgument : Rat := ((-15993989958593464110889 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082P08U_exact : q11EdgeS005G027082X - pinnedEdge 8 = q11EdgeS005G027082P08U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (40 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (-15993989958593464110889 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 8) = N3.frac (-15993989958593464110889) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P08U = N3.frac (-15993989958593464110889) (13704999256244439445000) := by simp only [q11EdgeS005G027082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-15993989958593464110889 : Int) * 13704999256244439445000 = (-15993989958593464110889 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 8) = q11EdgeS005G027082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P08LogArgument_exact : q11EdgeS005G027082P08U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P08LogArgument := by
  have hBridge1 : q11EdgeS005G027082P08U = N3.frac (-15993989958593464110889) (13704999256244439445000) := by simp only [q11EdgeS005G027082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15993989958593464110889 : Int) * (-15993989958593464110889 : Int) * (187827004613660638359783856482271908025000000 : Int) = (255807714795588559824336328556237271288370321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P08U * q11EdgeS005G027082P08U) = N3.frac (255807714795588559824336328556237271288370321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08U ^ 2) = (q11EdgeS005G027082P08U * q11EdgeS005G027082P08U) := pow_two q11EdgeS005G027082P08U
  have hBridge8 : (q11EdgeS005G027082P08U ^ 2) = N3.frac (255807714795588559824336328556237271288370321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((255807714795588559824336328556237271288370321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (337451791795177890941241953556237271288370321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P08U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (337451791795177890941241953556237271288370321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P08LogArgument = N3.frac (337451791795177890941241953556237271288370321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (337451791795177890941241953556237271288370321 : Int) * 187827004613660638359783856482271908025000000 = (337451791795177890941241953556237271288370321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P08U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P08AtanArgument_exact : q11EdgeS005G027082P08U / q11EdgeS005G027082Y = q11EdgeS005G027082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P08U = N3.frac (-15993989958593464110889) (13704999256244439445000) := by simp only [q11EdgeS005G027082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15993989958593464110889 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (-15993989958593464110889 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P08U / q11EdgeS005G027082Y) = N3.frac (-15993989958593464110889) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P08AtanArgument = N3.frac (-15993989958593464110889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-15993989958593464110889 : Int) * 9035711206075000000000 = (-15993989958593464110889 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P08U / q11EdgeS005G027082Y) = q11EdgeS005G027082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P08LogK : Int := 1
def q11EdgeS005G027082P08LogDown : Rat := ((123462068745 : Rat) / 137438953472)
def q11EdgeS005G027082P08LogUp : Rat := ((987696549961 : Rat) / 1099511627776)
def q11EdgeS005G027082P08LogY : Rat := ((-13976884727 : Rat) / 260901022217)
theorem q11EdgeS005G027082P08LogK_exact : logRed q11EdgeS005G027082P08LogArgument = q11EdgeS005G027082P08LogK := by
  have hBridge1 : q11EdgeS005G027082P08LogArgument = N3.frac (337451791795177890941241953556237271288370321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-36213105014310760941064635459711633126675919 : Int) * 337451791795177890941241953556237271288370321 + (65060810604319966750874998690248791371874457 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P08LogArgument.num = (337451791795177890941241953556237271288370321 : Int) ∧ q11EdgeS005G027082P08LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (-36213105014310760941064635459711633126675919) (65060810604319966750874998690248791371874457) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 337451791795177890941241953556237271288370321 := by decide +kernel
  have hInt6 : (337451791795177890941241953556237271288370321 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 337451791795177890941241953556237271288370321 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (337451791795177890941241953556237271288370321 : Int) * 1 * (187827004613660638359783856482271908025000000 : Int) = (337451791795177890941241953556237271288370321 : Int) * 187827004613660638359783856482271908025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P08LogArgument / pow2z (0 : Int)) = N3.frac (337451791795177890941241953556237271288370321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 187827004613660638359783856482271908025000000 < (337451791795177890941241953556237271288370321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (147 : Int) - 147 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 337451791795177890941241953556237271288370321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G027082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G027082P08LogDown_exact : rdn (q11EdgeS005G027082P08LogArgument / pow2z q11EdgeS005G027082P08LogK) = q11EdgeS005G027082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogArgument = N3.frac (337451791795177890941241953556237271288370321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (375654009227321276719567712964543816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (337451791795177890941241953556237271288370321 : Int) * 1 * (375654009227321276719567712964543816050000000 : Int) = (337451791795177890941241953556237271288370321 : Int) * 187827004613660638359783856482271908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P08LogArgument / pow2z q11EdgeS005G027082P08LogK) = N3.frac (337451791795177890941241953556237271288370321) (375654009227321276719567712964543816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (375654009227321276719567712964543816050000000 : Nat) := by decide +kernel
  have hInt17 : (987696549960 : Int) * 375654009227321276719567712964543816050000000 ≤ (337451791795177890941241953556237271288370321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (337451791795177890941241953556237271288370321 : Int) * 1099511627776 < ((987696549960 : Int)+1) * 375654009227321276719567712964543816050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082P08LogArgument / pow2z q11EdgeS005G027082P08LogK)) = N3.frac (987696549960) 1099511627776 := root129_rdn_cert (987696549960 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P08LogDown = N3.frac (123462068745) (137438953472) := by simp only [q11EdgeS005G027082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (987696549960 : Int) * 137438953472 = (123462068745 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082P08LogArgument / pow2z q11EdgeS005G027082P08LogK)) = q11EdgeS005G027082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P08LogUp_exact : rup (q11EdgeS005G027082P08LogArgument / pow2z q11EdgeS005G027082P08LogK) = q11EdgeS005G027082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G027082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogArgument = N3.frac (337451791795177890941241953556237271288370321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (375654009227321276719567712964543816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (337451791795177890941241953556237271288370321 : Int) * 1 * (375654009227321276719567712964543816050000000 : Int) = (337451791795177890941241953556237271288370321 : Int) * 187827004613660638359783856482271908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P08LogArgument / pow2z q11EdgeS005G027082P08LogK) = N3.frac (337451791795177890941241953556237271288370321) (375654009227321276719567712964543816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (375654009227321276719567712964543816050000000 : Nat) := by decide +kernel
  have hInt17 : ((987696549961 : Int)-1) * 375654009227321276719567712964543816050000000 < (337451791795177890941241953556237271288370321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (337451791795177890941241953556237271288370321 : Int) * 1099511627776 ≤ (987696549961 : Int) * 375654009227321276719567712964543816050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082P08LogArgument / pow2z q11EdgeS005G027082P08LogK)) = N3.frac (987696549961) 1099511627776 := root129_rup_cert (987696549961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P08LogUp = N3.frac (987696549961) (1099511627776) := by simp only [q11EdgeS005G027082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (987696549961 : Int) * 1099511627776 = (987696549961 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082P08LogArgument / pow2z q11EdgeS005G027082P08LogK)) = q11EdgeS005G027082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P08LogY_exact : logCoordinate q11EdgeS005G027082P08LogDown = q11EdgeS005G027082P08LogY := by
  have hBridge1 : q11EdgeS005G027082P08LogDown = N3.frac (123462068745) (137438953472) := by simp only [q11EdgeS005G027082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((123462068745 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-13976884727 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P08LogDown - (1 : Rat)) = N3.frac (-13976884727) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((123462068745 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (260901022217 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P08LogDown + (1 : Rat)) = N3.frac (260901022217) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-13976884727 : Int) * 137438953472 * (260901022217 : Int) = (-13976884727 : Int) * 137438953472 * (260901022217 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P08LogDown - (1 : Rat)) / (q11EdgeS005G027082P08LogDown + (1 : Rat))) = N3.frac (-13976884727) (260901022217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P08LogDown = ((q11EdgeS005G027082P08LogDown - (1 : Rat)) / (q11EdgeS005G027082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P08LogDown = N3.frac (-13976884727) (260901022217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-13976884727 : Int) * 260901022217 = (-13976884727 : Int) * 260901022217 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P08LogDown = q11EdgeS005G027082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P08LogH0 : Rat := ((5068471703763482342953206109434385117495123287321277006447896228996332163688516522056366785003164485971283375303653932 : Rat) / 5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785)
def q11EdgeS005G027082P08LogH1 : Rat := ((24839162780766776209393018272858687838479005503713863380658388433436358374957420630652774324643 : Rat) / 74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065)
def q11EdgeS005G027082P08LogH2 : Rat := ((219017729751869890861695536630437819753881212607664229753147725958123872 : Rat) / 1092843372950958304853356545595588710096879610357662212156667187865742585)
def q11EdgeS005G027082P08LogH3 : Rat := ((459736432752123258600070893243456465329636312399 : Rat) / 3210970808480828729136630811695055415260284119253)
def q11EdgeS005G027082P08LogH4 : Rat := ((750520957092677416326740 : Rat) / 6738864995993677231913811)
def q11EdgeS005G027082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P08LogP1 : Rat := ((195353306671845864529 : Rat) / 68069343393875527595089)
def q11EdgeS005G027082P08LogP2 : Rat := ((38162914427624257967713431432719420391841 : Rat) / 4633435510073345929490087751363716327936917921)
def q11EdgeS005G027082P08LogP3 : Rat := ((7455251525671092756363126884876602254190496866990208582907889 : Rat) / 315394912828559395340074039132926034659994115543336857765271915689969)
def q11EdgeS005G027082P08LogP4 : Rat := ((1456408037610171745133830923261060200230809413699864096959733817192820657979369281 : Rat) / 21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241)
def q11EdgeS005G027082P08LogP5 : Rat := ((284514126010601106774873466497687696624151828207372138980405360820337401914992907690392962839590133649 : Rat) / 1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449)
def q11EdgeS005G027082P08LogP6 : Rat := ((55580775311021156216035675812132635964775207404154160725451479460894163730750361918923239964004633080016197683431058436321 : Rat) / 99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961)
theorem q11EdgeS005G027082P08LogH6_exact : hsum (q11EdgeS005G027082P08LogY ^ 2) 6 0 = q11EdgeS005G027082P08LogH6 := by
  have hBridge1 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge8 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P08LogH5_exact : hsum (q11EdgeS005G027082P08LogY ^ 2) 5 1 = q11EdgeS005G027082P08LogH5 := by
  have hBridge1 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge8 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (195353306671845864529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 68069343393875527595089 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH6)) = q11EdgeS005G027082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 5 0 q11EdgeS005G027082P08LogH6 q11EdgeS005G027082P08LogH5 q11EdgeS005G027082P08LogH6_exact hBridge32
theorem q11EdgeS005G027082P08LogH4_exact : hsum (q11EdgeS005G027082P08LogY ^ 2) 4 2 = q11EdgeS005G027082P08LogH4 := by
  have hBridge1 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge8 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogH4 = N3.frac (750520957092677416326740) (6738864995993677231913811) := by simp only [q11EdgeS005G027082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (748762777332630803545979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (195353306671845864529 : Int) * (1 : Int) * (748762777332630803545979 : Int) = (195353306671845864529 : Int) * 68069343393875527595089 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH5) = N3.frac (195353306671845864529) (748762777332630803545979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (748762777332630803545979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6738864995993677231913811 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 748762777332630803545979 + (195353306671845864529 : Int) * 9) * (6738864995993677231913811 : Int) = (750520957092677416326740 : Int) * 9 * 748762777332630803545979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH5)) = N3.frac (750520957092677416326740) (6738864995993677231913811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6738864995993677231913811 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6738864995993677231913811 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (750520957092677416326740 : Int) * 6738864995993677231913811 = (750520957092677416326740 : Int) * 6738864995993677231913811 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH5)) = q11EdgeS005G027082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 4 1 q11EdgeS005G027082P08LogH5 q11EdgeS005G027082P08LogH4 q11EdgeS005G027082P08LogH5_exact hBridge32
theorem q11EdgeS005G027082P08LogH3_exact : hsum (q11EdgeS005G027082P08LogY ^ 2) 3 3 = q11EdgeS005G027082P08LogH3 := by
  have hBridge1 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge8 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogH3 = N3.frac (459736432752123258600070893243456465329636312399) (3210970808480828729136630811695055415260284119253) := by simp only [q11EdgeS005G027082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P08LogH4 = N3.frac (750520957092677416326740) (6738864995993677231913811) := by simp only [q11EdgeS005G027082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6738864995993677231913811 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (458710115497261247019518687385007916465754874179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (195353306671845864529 : Int) * (750520957092677416326740 : Int) * (458710115497261247019518687385007916465754874179 : Int) = (146616750694573082936029408349792694840205460 : Int) * 68069343393875527595089 * 6738864995993677231913811 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH4) = N3.frac (146616750694573082936029408349792694840205460) (458710115497261247019518687385007916465754874179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (458710115497261247019518687385007916465754874179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3210970808480828729136630811695055415260284119253 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 458710115497261247019518687385007916465754874179 + (146616750694573082936029408349792694840205460 : Int) * 7) * (3210970808480828729136630811695055415260284119253 : Int) = (459736432752123258600070893243456465329636312399 : Int) * 7 * 458710115497261247019518687385007916465754874179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH4)) = N3.frac (459736432752123258600070893243456465329636312399) (3210970808480828729136630811695055415260284119253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3210970808480828729136630811695055415260284119253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3210970808480828729136630811695055415260284119253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (459736432752123258600070893243456465329636312399 : Int) * 3210970808480828729136630811695055415260284119253 = (459736432752123258600070893243456465329636312399 : Int) * 3210970808480828729136630811695055415260284119253 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH4)) = q11EdgeS005G027082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 3 2 q11EdgeS005G027082P08LogH4 q11EdgeS005G027082P08LogH3 q11EdgeS005G027082P08LogH4_exact hBridge32
theorem q11EdgeS005G027082P08LogH2_exact : hsum (q11EdgeS005G027082P08LogY ^ 2) 2 4 = q11EdgeS005G027082P08LogH2 := by
  have hBridge1 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge8 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogH2 = N3.frac (219017729751869890861695536630437819753881212607664229753147725958123872) (1092843372950958304853356545595588710096879610357662212156667187865742585) := by simp only [q11EdgeS005G027082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P08LogH3 = N3.frac (459736432752123258600070893243456465329636312399) (3210970808480828729136630811695055415260284119253) := by simp only [q11EdgeS005G027082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3210970808480828729136630811695055415260284119253 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (218568674590191660970671309119117742019375922071532442431333437573148517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (195353306671845864529 : Int) * (459736432752123258600070893243456465329636312399 : Int) * (218568674590191660970671309119117742019375922071532442431333437573148517 : Int) = (89811032335645978204845502264015546901058107226357464362857676995071 : Int) * 68069343393875527595089 * 3210970808480828729136630811695055415260284119253 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH3) = N3.frac (89811032335645978204845502264015546901058107226357464362857676995071) (218568674590191660970671309119117742019375922071532442431333437573148517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (218568674590191660970671309119117742019375922071532442431333437573148517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1092843372950958304853356545595588710096879610357662212156667187865742585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 218568674590191660970671309119117742019375922071532442431333437573148517 + (89811032335645978204845502264015546901058107226357464362857676995071 : Int) * 5) * (1092843372950958304853356545595588710096879610357662212156667187865742585 : Int) = (219017729751869890861695536630437819753881212607664229753147725958123872 : Int) * 5 * 218568674590191660970671309119117742019375922071532442431333437573148517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH3)) = N3.frac (219017729751869890861695536630437819753881212607664229753147725958123872) (1092843372950958304853356545595588710096879610357662212156667187865742585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1092843372950958304853356545595588710096879610357662212156667187865742585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1092843372950958304853356545595588710096879610357662212156667187865742585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (219017729751869890861695536630437819753881212607664229753147725958123872 : Int) * 1092843372950958304853356545595588710096879610357662212156667187865742585 = (219017729751869890861695536630437819753881212607664229753147725958123872 : Int) * 1092843372950958304853356545595588710096879610357662212156667187865742585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH3)) = q11EdgeS005G027082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 2 3 q11EdgeS005G027082P08LogH3 q11EdgeS005G027082P08LogH2 q11EdgeS005G027082P08LogH3_exact hBridge32
theorem q11EdgeS005G027082P08LogH1_exact : hsum (q11EdgeS005G027082P08LogY ^ 2) 1 5 = q11EdgeS005G027082P08LogH1 := by
  have hBridge1 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge8 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogH1 = N3.frac (24839162780766776209393018272858687838479005503713863380658388433436358374957420630652774324643) (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065) := by simp only [q11EdgeS005G027082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P08LogH2 = N3.frac (219017729751869890861695536630437819753881212607664229753147725958123872) (1092843372950958304853356545595588710096879610357662212156667187865742585) := by simp only [q11EdgeS005G027082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1092843372950958304853356545595588710096879610357662212156667187865742585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (195353306671845864529 : Int) * (219017729751869890861695536630437819753881212607664229753147725958123872 : Int) * (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 : Int) = (42785837726788498854015323326500842894609885802520285507788001102153934158106939634712936288 : Int) * 68069343393875527595089 * 1092843372950958304853356545595588710096879610357662212156667187865742585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH2) = N3.frac (42785837726788498854015323326500842894609885802520285507788001102153934158106939634712936288) (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 + (42785837726788498854015323326500842894609885802520285507788001102153934158106939634712936288 : Int) * 3) * (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 : Int) = (24839162780766776209393018272858687838479005503713863380658388433436358374957420630652774324643 : Int) * 3 * 74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH2)) = N3.frac (24839162780766776209393018272858687838479005503713863380658388433436358374957420630652774324643) (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24839162780766776209393018272858687838479005503713863380658388433436358374957420630652774324643 : Int) * 74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 = (24839162780766776209393018272858687838479005503713863380658388433436358374957420630652774324643 : Int) * 74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH2)) = q11EdgeS005G027082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 1 4 q11EdgeS005G027082P08LogH2 q11EdgeS005G027082P08LogH1 q11EdgeS005G027082P08LogH2_exact hBridge32
theorem q11EdgeS005G027082P08LogH0_exact : hsum (q11EdgeS005G027082P08LogY ^ 2) 0 6 = q11EdgeS005G027082P08LogH0 := by
  have hBridge1 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge8 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P08LogH0 = N3.frac (5068471703763482342953206109434385117495123287321277006447896228996332163688516522056366785003164485971283375303653932) (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785) := by simp only [q11EdgeS005G027082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P08LogH1 = N3.frac (24839162780766776209393018272858687838479005503713863380658388433436358374957420630652774324643) (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065) := by simp only [q11EdgeS005G027082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (195353306671845864529 : Int) * (24839162780766776209393018272858687838479005503713863380658388433436358374957420630652774324643 : Int) * (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 : Int) = (4852412584183031740087888828841276631934307283834164254502742300324983143426663892155362209555740883510110444288147 : Int) * 68069343393875527595089 * 74389130829119963131617008848596560986753186853734029285451801297002613322397941073054184165065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH1) = N3.frac (4852412584183031740087888828841276631934307283834164254502742300324983143426663892155362209555740883510110444288147) (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 + (4852412584183031740087888828841276631934307283834164254502742300324983143426663892155362209555740883510110444288147 : Int) * 1) * (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 : Int) = (5068471703763482342953206109434385117495123287321277006447896228996332163688516522056366785003164485971283375303653932 : Int) * 1 * 5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH1)) = N3.frac (5068471703763482342953206109434385117495123287321277006447896228996332163688516522056366785003164485971283375303653932) (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5068471703763482342953206109434385117495123287321277006447896228996332163688516522056366785003164485971283375303653932 : Int) * 5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 = (5068471703763482342953206109434385117495123287321277006447896228996332163688516522056366785003164485971283375303653932 : Int) * 5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P08LogY ^ 2) * q11EdgeS005G027082P08LogH1)) = q11EdgeS005G027082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 0 5 q11EdgeS005G027082P08LogH1 q11EdgeS005G027082P08LogH0 q11EdgeS005G027082P08LogH1_exact hBridge32
theorem q11EdgeS005G027082P08LogP0_exact : (q11EdgeS005G027082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P08LogP0 := by
  have hBridge1 : q11EdgeS005G027082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P08LogP1_exact : (q11EdgeS005G027082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P08LogP1 := by
  have hBridge1 : q11EdgeS005G027082P08LogP1 = N3.frac (195353306671845864529) (68069343393875527595089) := by simp only [q11EdgeS005G027082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge10 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (195353306671845864529 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 1 * 68069343393875527595089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P08LogP0 * (q11EdgeS005G027082P08LogY ^ 2)) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (195353306671845864529 : Int) * 68069343393875527595089 = (195353306671845864529 : Int) * 68069343393875527595089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P08LogP0 * (q11EdgeS005G027082P08LogY ^ 2)) = q11EdgeS005G027082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 0 q11EdgeS005G027082P08LogP0 q11EdgeS005G027082P08LogP1 q11EdgeS005G027082P08LogP0_exact hBridge19
theorem q11EdgeS005G027082P08LogP2_exact : (q11EdgeS005G027082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P08LogP2 := by
  have hBridge1 : q11EdgeS005G027082P08LogP2 = N3.frac (38162914427624257967713431432719420391841) (4633435510073345929490087751363716327936917921) := by simp only [q11EdgeS005G027082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P08LogP1 = N3.frac (195353306671845864529) (68069343393875527595089) := by simp only [q11EdgeS005G027082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge10 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge9.trans hBridge8
  have hInt11 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4633435510073345929490087751363716327936917921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (195353306671845864529 : Int) * (195353306671845864529 : Int) * (4633435510073345929490087751363716327936917921 : Int) = (38162914427624257967713431432719420391841 : Int) * 68069343393875527595089 * 68069343393875527595089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P08LogP1 * (q11EdgeS005G027082P08LogY ^ 2)) = N3.frac (38162914427624257967713431432719420391841) (4633435510073345929490087751363716327936917921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4633435510073345929490087751363716327936917921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4633435510073345929490087751363716327936917921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38162914427624257967713431432719420391841 : Int) * 4633435510073345929490087751363716327936917921 = (38162914427624257967713431432719420391841 : Int) * 4633435510073345929490087751363716327936917921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P08LogP1 * (q11EdgeS005G027082P08LogY ^ 2)) = q11EdgeS005G027082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 1 q11EdgeS005G027082P08LogP1 q11EdgeS005G027082P08LogP2 q11EdgeS005G027082P08LogP1_exact hBridge19
theorem q11EdgeS005G027082P08LogP3_exact : (q11EdgeS005G027082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P08LogP3 := by
  have hBridge1 : q11EdgeS005G027082P08LogP3 = N3.frac (7455251525671092756363126884876602254190496866990208582907889) (315394912828559395340074039132926034659994115543336857765271915689969) := by simp only [q11EdgeS005G027082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P08LogP2 = N3.frac (38162914427624257967713431432719420391841) (4633435510073345929490087751363716327936917921) := by simp only [q11EdgeS005G027082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge10 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge9.trans hBridge8
  have hInt11 : (4633435510073345929490087751363716327936917921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (315394912828559395340074039132926034659994115543336857765271915689969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38162914427624257967713431432719420391841 : Int) * (195353306671845864529 : Int) * (315394912828559395340074039132926034659994115543336857765271915689969 : Int) = (7455251525671092756363126884876602254190496866990208582907889 : Int) * 4633435510073345929490087751363716327936917921 * 68069343393875527595089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P08LogP2 * (q11EdgeS005G027082P08LogY ^ 2)) = N3.frac (7455251525671092756363126884876602254190496866990208582907889) (315394912828559395340074039132926034659994115543336857765271915689969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (315394912828559395340074039132926034659994115543336857765271915689969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (315394912828559395340074039132926034659994115543336857765271915689969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7455251525671092756363126884876602254190496866990208582907889 : Int) * 315394912828559395340074039132926034659994115543336857765271915689969 = (7455251525671092756363126884876602254190496866990208582907889 : Int) * 315394912828559395340074039132926034659994115543336857765271915689969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P08LogP2 * (q11EdgeS005G027082P08LogY ^ 2)) = q11EdgeS005G027082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 2 q11EdgeS005G027082P08LogP2 q11EdgeS005G027082P08LogP3 q11EdgeS005G027082P08LogP2_exact hBridge19
theorem q11EdgeS005G027082P08LogP4_exact : (q11EdgeS005G027082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P08LogP4 := by
  have hBridge1 : q11EdgeS005G027082P08LogP4 = N3.frac (1456408037610171745133830923261060200230809413699864096959733817192820657979369281) (21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241) := by simp only [q11EdgeS005G027082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P08LogP3 = N3.frac (7455251525671092756363126884876602254190496866990208582907889) (315394912828559395340074039132926034659994115543336857765271915689969) := by simp only [q11EdgeS005G027082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge10 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge9.trans hBridge8
  have hInt11 : (315394912828559395340074039132926034659994115543336857765271915689969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7455251525671092756363126884876602254190496866990208582907889 : Int) * (195353306671845864529 : Int) * (21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241 : Int) = (1456408037610171745133830923261060200230809413699864096959733817192820657979369281 : Int) * 315394912828559395340074039132926034659994115543336857765271915689969 * 68069343393875527595089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P08LogP3 * (q11EdgeS005G027082P08LogY ^ 2)) = N3.frac (1456408037610171745133830923261060200230809413699864096959733817192820657979369281) (21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1456408037610171745133830923261060200230809413699864096959733817192820657979369281 : Int) * 21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241 = (1456408037610171745133830923261060200230809413699864096959733817192820657979369281 : Int) * 21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P08LogP3 * (q11EdgeS005G027082P08LogY ^ 2)) = q11EdgeS005G027082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 3 q11EdgeS005G027082P08LogP3 q11EdgeS005G027082P08LogP4 q11EdgeS005G027082P08LogP3_exact hBridge19
theorem q11EdgeS005G027082P08LogP5_exact : (q11EdgeS005G027082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P08LogP5 := by
  have hBridge1 : q11EdgeS005G027082P08LogP5 = N3.frac (284514126010601106774873466497687696624151828207372138980405360820337401914992907690392962839590133649) (1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449) := by simp only [q11EdgeS005G027082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P08LogP4 = N3.frac (1456408037610171745133830923261060200230809413699864096959733817192820657979369281) (21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241) := by simp only [q11EdgeS005G027082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge10 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge9.trans hBridge8
  have hInt11 : (21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1456408037610171745133830923261060200230809413699864096959733817192820657979369281 : Int) * (195353306671845864529 : Int) * (1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449 : Int) = (284514126010601106774873466497687696624151828207372138980405360820337401914992907690392962839590133649 : Int) * 21468724626008647368432037185742153242930212656200297052078441932756886961731007524690962241 * 68069343393875527595089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P08LogP4 * (q11EdgeS005G027082P08LogY ^ 2)) = N3.frac (284514126010601106774873466497687696624151828207372138980405360820337401914992907690392962839590133649) (1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (284514126010601106774873466497687696624151828207372138980405360820337401914992907690392962839590133649 : Int) * 1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449 = (284514126010601106774873466497687696624151828207372138980405360820337401914992907690392962839590133649 : Int) * 1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P08LogP4 * (q11EdgeS005G027082P08LogY ^ 2)) = q11EdgeS005G027082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 4 q11EdgeS005G027082P08LogP4 q11EdgeS005G027082P08LogP5 q11EdgeS005G027082P08LogP4_exact hBridge19
theorem q11EdgeS005G027082P08LogP6_exact : (q11EdgeS005G027082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P08LogP6 := by
  have hBridge1 : q11EdgeS005G027082P08LogP6 = N3.frac (55580775311021156216035675812132635964775207404154160725451479460894163730750361918923239964004633080016197683431058436321) (99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961) := by simp only [q11EdgeS005G027082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P08LogP5 = N3.frac (284514126010601106774873466497687696624151828207372138980405360820337401914992907690392962839590133649) (1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449) := by simp only [q11EdgeS005G027082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge10 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge9.trans hBridge8
  have hInt11 : (1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (284514126010601106774873466497687696624151828207372138980405360820337401914992907690392962839590133649 : Int) * (195353306671845864529 : Int) * (99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961 : Int) = (55580775311021156216035675812132635964775207404154160725451479460894163730750361918923239964004633080016197683431058436321 : Int) * 1461361988796334577550683469150229102702219041857847862104875465135932808238121171187362603980839464671796036034449 * 68069343393875527595089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P08LogP5 * (q11EdgeS005G027082P08LogY ^ 2)) = N3.frac (55580775311021156216035675812132635964775207404154160725451479460894163730750361918923239964004633080016197683431058436321) (99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55580775311021156216035675812132635964775207404154160725451479460894163730750361918923239964004633080016197683431058436321 : Int) * 99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961 = (55580775311021156216035675812132635964775207404154160725451479460894163730750361918923239964004633080016197683431058436321 : Int) * 99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P08LogP5 * (q11EdgeS005G027082P08LogY ^ 2)) = q11EdgeS005G027082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08LogY ^ 2) 5 q11EdgeS005G027082P08LogP5 q11EdgeS005G027082P08LogP6 q11EdgeS005G027082P08LogP5_exact hBridge19
def q11EdgeS005G027082P08LogPositive : QI := ⟨((40262831443 : Rat) / 68719476736), ((322102651545 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082P08LogPositive_exact : logPos q11EdgeS005G027082P08LogArgument q11EdgeS005G027082P08LogK = q11EdgeS005G027082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P08LogArgument q11EdgeS005G027082P08LogK q11EdgeS005G027082P08LogDown q11EdgeS005G027082P08LogUp q11EdgeS005G027082P08LogY q11EdgeS005G027082P08LogH0 q11EdgeS005G027082P08LogP6 q11EdgeS005G027082P08LogPositive
    q11EdgeS005G027082P08LogDown_exact q11EdgeS005G027082P08LogUp_exact q11EdgeS005G027082P08LogY_exact q11EdgeS005G027082P08LogH0_exact q11EdgeS005G027082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P08LogDown = N3.frac (123462068745) (137438953472) := by simp only [q11EdgeS005G027082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P08LogUp = N3.frac (987696549961) (1099511627776) := by simp only [q11EdgeS005G027082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P08LogY = N3.frac (-13976884727) (260901022217) := by simp only [q11EdgeS005G027082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P08LogH0 = N3.frac (5068471703763482342953206109434385117495123287321277006447896228996332163688516522056366785003164485971283375303653932) (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785) := by simp only [q11EdgeS005G027082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P08LogP6 = N3.frac (55580775311021156216035675812132635964775207404154160725451479460894163730750361918923239964004633080016197683431058436321) (99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961) := by simp only [q11EdgeS005G027082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (123462068745 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (260901022217 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-13976884727 : Int) * 1 < (0 : Int) * 260901022217 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082P08LogY) = N3.frac (13976884727) (260901022217) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13976884727) (260901022217))
  have hInt18 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-13976884727 : Int) * (5068471703763482342953206109434385117495123287321277006447896228996332163688516522056366785003164485971283375303653932 : Int) * (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 : Int) = (-70841444745563484779556842546636547957353689171542789333557881324339729557676890562416791550420822350640836368870649629464296564 : Int) * 260901022217 * 5063619291179299311213118220605543840863188980037442842193393486696007180545089858164211422793608745087773264859365785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0) = N3.frac (-70841444745563484779556842546636547957353689171542789333557881324339729557676890562416791550420822350640836368870649629464296564) (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-70841444745563484779556842546636547957353689171542789333557881324339729557676890562416791550420822350640836368870649629464296564 : Int) * (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 : Int) = (-141682889491126969559113685093273095914707378343085578667115762648679459115353781124833583100841644701281672737741299258928593128 : Int) * 1 * 1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) = N3.frac (-141682889491126969559113685093273095914707378343085578667115762648679459115353781124833583100841644701281672737741299258928593128) (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25952855509813120230799589903676312506490867615015985045158679479216663562033912042552146455594052890860450524875998962060111119203899883004729090537 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13976884727 : Int) * (55580775311021156216035675812132635964775207404154160725451479460894163730750361918923239964004633080016197683431058436321 : Int) * (25952855509813120230799589903676312506490867615015985045158679479216663562033912042552146455594052890860450524875998962060111119203899883004729090537 : Int) = (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367 : Int) * 260901022217 * 99473951038134579846622394897936631362212979792067539046589183181148331460827792830771339068639877972442733493224590718661021317327220961 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) = N3.frac (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367) (25952855509813120230799589903676312506490867615015985045158679479216663562033912042552146455594052890860450524875998962060111119203899883004729090537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (260901022217 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-13976884727 : Int) * (-13976884727 : Int) * (68069343393875527595089 : Int) = (195353306671845864529 : Int) * 260901022217 * 260901022217 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) = N3.frac (195353306671845864529) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082P08LogY ^ 2) = (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogY) := pow_two q11EdgeS005G027082P08LogY
  have hBridge39 : (q11EdgeS005G027082P08LogY ^ 2) = N3.frac (195353306671845864529) (68069343393875527595089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 68069343393875527595089 - (195353306671845864529 : Int) * 1) * (68069343393875527595089 : Int) = (67873990087203681730560 : Int) * 1 * 68069343393875527595089 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2)) = N3.frac (67873990087203681730560) (68069343393875527595089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25952855509813120230799589903676312506490867615015985045158679479216663562033912042552146455594052890860450524875998962060111119203899883004729090537 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (68069343393875527595089 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (25878372991125055535046962446957750865409981439799150361172623721411253362580875585262412012324551764159778294937040231487056019447853721055637012480 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (67873990087203681730560 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367 : Int) * 68069343393875527595089 * (25878372991125055535046962446957750865409981439799150361172623721411253362580875585262412012324551764159778294937040231487056019447853721055637012480 : Int) = (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367 : Int) * 25952855509813120230799589903676312506490867615015985045158679479216663562033912042552146455594052890860450524875998962060111119203899883004729090537 * (67873990087203681730560 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))) = N3.frac (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367) (25878372991125055535046962446957750865409981439799150361172623721411253362580875585262412012324551764159778294937040231487056019447853721055637012480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (25878372991125055535046962446957750865409981439799150361172623721411253362580875585262412012324551764159778294937040231487056019447853721055637012480 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367 : Int) * (12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240 : Int) = (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367 : Int) * 1 * 25878372991125055535046962446957750865409981439799150361172623721411253362580875585262412012324551764159778294937040231487056019447853721055637012480 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2)))) = N3.frac (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367) (12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G027082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G027082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((987696549961 : Int) * 137438953472 - (123462068745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082P08LogUp - q11EdgeS005G027082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (987696549960 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (123462068745 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (987696549960 : Int) = (1 : Int) * 1099511627776 * (123462068745 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P08LogUp - q11EdgeS005G027082P08LogDown) / q11EdgeS005G027082P08LogDown) = N3.frac (1) (987696549960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-141682889491126969559113685093273095914707378343085578667115762648679459115353781124833583100841644701281672737741299258928593128 : Int) * 12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240 - (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367 : Int) * 1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345) * (2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440 : Int) = (-320552767894904400199310921610104633678132109073142488421390444191722567666790804160675662640951106628387425029017958850452511140017904760267395376833 : Int) * 1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 * 12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) = N3.frac (-320552767894904400199310921610104633678132109073142488421390444191722567666790804160675662640951106628387425029017958850452511140017904760267395376833) (2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-320552767894904400199310921610104633678132109073142488421390444191722567666790804160675662640951106628387425029017958850452511140017904760267395376833 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440) * (285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 : Int) = (167010396911152432650431179616316929073464720626733321760746980058845192352178755461454058352743351267876610207196508227842475178274923250191253976942298648977751823 : Int) * 2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) + ((q11EdgeS005G027082P08LogK : Rat) * L2.lo)) = N3.frac (167010396911152432650431179616316929073464720626733321760746980058845192352178755461454058352743351267876610207196508227842475178274923250191253976942298648977751823) (285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-141682889491126969559113685093273095914707378343085578667115762648679459115353781124833583100841644701281672737741299258928593128 : Int) * 12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240 + (776846089559430273089790149745719960914317506355379605397066023456525830811762073754320644938252385853317362314160341616059486969367 : Int) * 1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345) * (2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440 : Int) = (-320552767894904041296417545153318466195082926550520546006702508006344874222287967245741827606873032132249463556415694617831121997940078140784415529279 : Int) * 1321103449186400161725306554096054500818414380538218444462966179083098063336586019255162303252560495407750622190132018052814645345 * 12939186495562527767523481223478875432704990719899575180586311860705626681290437792631206006162275882079889147468520115743528009723926860527818506240 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) = N3.frac (-320552767894904041296417545153318466195082926550520546006702508006344874222287967245741827606873032132249463556415694617831121997940078140784415529279) (2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (987696549960 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (597790416094988782859584832524724044990970571259360373343087607964599952675618226019561717484697145752090878613045629347350994049245420956385214988288 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-320552767894904041296417545153318466195082926550520546006702508006344874222287967245741827606873032132249463556415694617831121997940078140784415529279 : Int) * 987696549960 + (1 : Int) * 2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440) * (597790416094988782859584832524724044990970571259360373343087607964599952675618226019561717484697145752090878613045629347350994049245420956385214988288 : Int) = (-64110553578375571341002081137055234296572104358248248401448475244247915428743888334653264338122153266808102657305768565461662382365688107889510984563 : Int) * 2988952080474943914297924162623620224954852856296801866715438039822999763378091130097808587423485728760454393065228146736754970246227104781926074941440 * 987696549960 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) + ((q11EdgeS005G027082P08LogUp - q11EdgeS005G027082P08LogDown) / q11EdgeS005G027082P08LogDown)) = N3.frac (-64110553578375571341002081137055234296572104358248248401448475244247915428743888334653264338122153266808102657305768565461662382365688107889510984563) (597790416094988782859584832524724044990970571259360373343087607964599952675618226019561717484697145752090878613045629347350994049245420956385214988288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (597790416094988782859584832524724044990970571259360373343087607964599952675618226019561717484697145752090878613045629347350994049245420956385214988288 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-64110553578375571341002081137055234296572104358248248401448475244247915428743888334653264338122153266808102657305768565461662382365688107889510984563 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 597790416094988782859584832524724044990970571259360373343087607964599952675618226019561717484697145752090878613045629347350994049245420956385214988288) * (285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 : Int) = (167010396911441066330516311071290474730581563988065725576884572453366885809761877765152821314485602799901443917858644472797981848392748984096721527626676996830642417 : Int) * 597790416094988782859584832524724044990970571259360373343087607964599952675618226019561717484697145752090878613045629347350994049245420956385214988288 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) + ((q11EdgeS005G027082P08LogUp - q11EdgeS005G027082P08LogDown) / q11EdgeS005G027082P08LogDown)) + ((q11EdgeS005G027082P08LogK : Rat) * L2.hi)) = N3.frac (167010396911441066330516311071290474730581563988065725576884572453366885809761877765152821314485602799901443917858644472797981848392748984096721527626676996830642417) (285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (644205303088 : Int) * 285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 ≤ (167010396911152432650431179616316929073464720626733321760746980058845192352178755461454058352743351267876610207196508227842475178274923250191253976942298648977751823 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (167010396911152432650431179616316929073464720626733321760746980058845192352178755461454058352743351267876610207196508227842475178274923250191253976942298648977751823 : Int) * 1099511627776 < ((644205303088 : Int)+1) * 285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) + ((q11EdgeS005G027082P08LogK : Rat) * L2.lo))) = N3.frac (644205303088) 1099511627776 := root129_rdn_cert (644205303088 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((644205303090 : Int)-1) * 285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 < (167010396911441066330516311071290474730581563988065725576884572453366885809761877765152821314485602799901443917858644472797981848392748984096721527626676996830642417 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (167010396911441066330516311071290474730581563988065725576884572453366885809761877765152821314485602799901443917858644472797981848392748984096721527626676996830642417 : Int) * 1099511627776 ≤ (644205303090 : Int) * 285048683211798087529938141119348547454343114499740778609794429762172676408585656175404413931225369335217894846461119340587136292097769239609344000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) + ((q11EdgeS005G027082P08LogUp - q11EdgeS005G027082P08LogDown) / q11EdgeS005G027082P08LogDown)) + ((q11EdgeS005G027082P08LogK : Rat) * L2.hi))) = N3.frac (644205303090) 1099511627776 := root129_rup_cert (644205303090 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082P08LogPositive.lo = N3.frac (40262831443) (68719476736) := by simp only [q11EdgeS005G027082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082P08LogPositive.hi = N3.frac (322102651545) (549755813888) := by simp only [q11EdgeS005G027082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (644205303088 : Int) * 68719476736 = (40262831443 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) + ((q11EdgeS005G027082P08LogK : Rat) * L2.lo))) = q11EdgeS005G027082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (644205303090 : Int) * 549755813888 = (322102651545 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082P08LogY * q11EdgeS005G027082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P08LogY) * q11EdgeS005G027082P08LogP6) / ((1 : Rat) - (q11EdgeS005G027082P08LogY ^ 2))))) + ((q11EdgeS005G027082P08LogUp - q11EdgeS005G027082P08LogDown) / q11EdgeS005G027082P08LogDown)) + ((q11EdgeS005G027082P08LogK : Rat) * L2.hi))) = q11EdgeS005G027082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082P08LogValue : QI := ⟨((40262831443 : Rat) / 68719476736), ((322102651545 : Rat) / 549755813888)⟩
theorem q11EdgeS005G027082P08LogValue_exact : logI q11EdgeS005G027082P08LogArgument = q11EdgeS005G027082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P08LogArgument q11EdgeS005G027082P08LogK q11EdgeS005G027082P08LogPositive q11EdgeS005G027082P08LogValue q11EdgeS005G027082P08LogK_exact q11EdgeS005G027082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P08LogArgument = N3.frac (337451791795177890941241953556237271288370321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (337451791795177890941241953556237271288370321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P08LogPositive.lo = N3.frac (40262831443) (68719476736) := by simp only [q11EdgeS005G027082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P08LogPositive.hi = N3.frac (322102651545) (549755813888) := by simp only [q11EdgeS005G027082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P08LogValue.lo = N3.frac (40262831443) (68719476736) := by simp only [q11EdgeS005G027082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P08LogValue.hi = N3.frac (322102651545) (549755813888) := by simp only [q11EdgeS005G027082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (40262831443 : Int) * 68719476736 = (40262831443 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P08LogPositive.lo = q11EdgeS005G027082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (322102651545 : Int) * 549755813888 = (322102651545 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P08LogPositive.hi = q11EdgeS005G027082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P08AtanMagnitude : Rat := ((15993989958593464110889 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082P08AtanReduced : Rat := ((9035711206075000000000 : Rat) / 15993989958593464110889)
def q11EdgeS005G027082P08AtanRatio : Rat := ((2077432453556535889111 : Rat) / 41023691123261928221778)
def q11EdgeS005G027082P08AtanDown : Rat := ((13919768529 : Rat) / 274877906944)
def q11EdgeS005G027082P08AtanUp : Rat := ((55679074117 : Rat) / 1099511627776)
def q11EdgeS005G027082P08AtanIndex : Nat := 2
theorem q11EdgeS005G027082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P08AtanArgument = q11EdgeS005G027082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P08AtanArgument = N3.frac (-15993989958593464110889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-15993989958593464110889 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P08AtanArgument) = N3.frac (15993989958593464110889) (9035711206075000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-15993989958593464110889) (9035711206075000000000))
  have hBridge8 : q11EdgeS005G027082P08AtanMagnitude = N3.frac (15993989958593464110889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15993989958593464110889 : Int) * 9035711206075000000000 = (15993989958593464110889 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P08AtanArgument) = q11EdgeS005G027082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P08AtanMagnitude = q11EdgeS005G027082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P08AtanMagnitude = N3.frac (15993989958593464110889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9035711206075000000000 < (15993989958593464110889 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9035711206075000000000 * (15993989958593464110889 : Int) = (9035711206075000000000 : Int) * 1 * (15993989958593464110889 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082P08AtanMagnitude) = N3.frac (9035711206075000000000) (15993989958593464110889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082P08AtanReduced = N3.frac (9035711206075000000000) (15993989958593464110889) := by simp only [q11EdgeS005G027082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9035711206075000000000 : Int) * 15993989958593464110889 = (9035711206075000000000 : Int) * 15993989958593464110889 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082P08AtanMagnitude) = q11EdgeS005G027082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082P08AtanIndex_exact : atIdx q11EdgeS005G027082P08AtanReduced = q11EdgeS005G027082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P08AtanReduced = N3.frac (9035711206075000000000) (15993989958593464110889) := by simp only [q11EdgeS005G027082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (15993989958593464110889 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 15993989958593464110889 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (15993989958593464110889 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 15993989958593464110889 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (15993989958593464110889 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9035711206075000000000 : Int) * 8 < (5 : Int) * 15993989958593464110889 := by decide +kernel
  have hBridge37 : q11EdgeS005G027082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G027082P08AtanIndex]
theorem q11EdgeS005G027082P08AtanRatio_exact : (q11EdgeS005G027082P08AtanReduced - (q11EdgeS005G027082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P08AtanReduced * ((q11EdgeS005G027082P08AtanIndex : Rat) / 4)) = q11EdgeS005G027082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P08AtanReduced = N3.frac (9035711206075000000000) (15993989958593464110889) := by simp only [q11EdgeS005G027082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G027082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G027082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31987979917186928221778 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9035711206075000000000 : Int) * 2 - (1 : Int) * 15993989958593464110889) * (31987979917186928221778 : Int) = (2077432453556535889111 : Int) * 15993989958593464110889 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P08AtanReduced - ((q11EdgeS005G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2077432453556535889111) (31987979917186928221778) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9035711206075000000000 : Int) * (1 : Int) * (15993989958593464110889 : Int) = (4517855603037500000000 : Int) * 15993989958593464110889 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P08AtanReduced * ((q11EdgeS005G027082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (4517855603037500000000) (15993989958593464110889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 15993989958593464110889 + (4517855603037500000000 : Int) * 1) * (15993989958593464110889 : Int) = (20511845561630964110889 : Int) * 1 * 15993989958593464110889 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P08AtanReduced * ((q11EdgeS005G027082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20511845561630964110889) (15993989958593464110889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31987979917186928221778 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15993989958593464110889 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41023691123261928221778 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20511845561630964110889 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2077432453556535889111 : Int) * 15993989958593464110889 * (41023691123261928221778 : Int) = (2077432453556535889111 : Int) * 31987979917186928221778 * (20511845561630964110889 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P08AtanReduced - ((q11EdgeS005G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P08AtanReduced * ((q11EdgeS005G027082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2077432453556535889111) (41023691123261928221778) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P08AtanRatio = N3.frac (2077432453556535889111) (41023691123261928221778) := by simp only [q11EdgeS005G027082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (41023691123261928221778 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (41023691123261928221778 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2077432453556535889111 : Int) * 41023691123261928221778 = (2077432453556535889111 : Int) * 41023691123261928221778 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P08AtanReduced - ((q11EdgeS005G027082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P08AtanReduced * ((q11EdgeS005G027082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P08AtanDown_exact : rdn q11EdgeS005G027082P08AtanRatio = q11EdgeS005G027082P08AtanDown := by
  have hBridge1 : q11EdgeS005G027082P08AtanRatio = N3.frac (2077432453556535889111) (41023691123261928221778) := by simp only [q11EdgeS005G027082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (41023691123261928221778 : Nat) := by decide +kernel
  have hInt3 : (55679074116 : Int) * 41023691123261928221778 ≤ (2077432453556535889111 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2077432453556535889111 : Int) * 1099511627776 < ((55679074116 : Int)+1) * 41023691123261928221778 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P08AtanRatio) = N3.frac (55679074116) 1099511627776 := root129_rdn_cert (55679074116 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (55679074116 : Int) * 274877906944 = (13919768529 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P08AtanRatio) = q11EdgeS005G027082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P08AtanUp_exact : rup q11EdgeS005G027082P08AtanRatio = q11EdgeS005G027082P08AtanUp := by
  have hBridge1 : q11EdgeS005G027082P08AtanRatio = N3.frac (2077432453556535889111) (41023691123261928221778) := by simp only [q11EdgeS005G027082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (41023691123261928221778 : Nat) := by decide +kernel
  have hInt3 : ((55679074117 : Int)-1) * 41023691123261928221778 < (2077432453556535889111 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2077432453556535889111 : Int) * 1099511627776 ≤ (55679074117 : Int) * 41023691123261928221778 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P08AtanRatio) = N3.frac (55679074117) 1099511627776 := root129_rup_cert (55679074117 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P08AtanUp = N3.frac (55679074117) (1099511627776) := by simp only [q11EdgeS005G027082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (55679074117 : Int) * 1099511627776 = (55679074117 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P08AtanRatio) = q11EdgeS005G027082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P08AtanH0 : Rat := ((947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G027082P08AtanH1 : Rat := ((12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G027082P08AtanH2 : Rat := ((33153935826462884584798973362154029114232017463143131229019174382424637 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G027082P08AtanH3 : Rat := ((62673907190344734630892471466292664192688977095 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G027082P08AtanH4 : Rat := ((829392661381949108195927 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G027082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P08AtanP1 : Rat := ((193759955900938823841 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G027082P08AtanP2 : Rat := ((37542920510733757742060938614004429993281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G027082P08AtanP3 : Rat := ((7274314622552224565579255789133870615548428711665207672612321 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G027082P08AtanP4 : Rat := ((1409470880475273477268120204347150142974845547961030664374305166529908469705144961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G027082P08AtanP5 : Rat := ((273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G027082P08AtanP6 : Rat := ((52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G027082P08AtanH6_exact : hsum (-q11EdgeS005G027082P08AtanDown ^ 2) 6 0 = q11EdgeS005G027082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge8 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (-193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P08AtanH5_exact : hsum (-q11EdgeS005G027082P08AtanDown ^ 2) 5 1 = q11EdgeS005G027082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge8 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (-193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-193759955900938823841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH6)) = q11EdgeS005G027082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P08AtanDown ^ 2) 5 0 q11EdgeS005G027082P08AtanH6 q11EdgeS005G027082P08AtanH5 q11EdgeS005G027082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_086a532ff8507465 : q11EdgeS005G027082P08AtanH4 = N3.frac (829392661381949108195927) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanH4_exact : hsum (-q11EdgeS005G027082P08AtanDown ^ 2) 4 2 = q11EdgeS005G027082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge8 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (-193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P08AtanH4 = N3.frac (829392661381949108195927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_086a532ff8507465
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-193759955900938823841 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-193759955900938823841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH5) = N3.frac (-193759955900938823841) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-193759955900938823841 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829392661381949108195927 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH5)) = N3.frac (829392661381949108195927) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829392661381949108195927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829392661381949108195927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH5)) = q11EdgeS005G027082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P08AtanDown ^ 2) 4 1 q11EdgeS005G027082P08AtanH5 q11EdgeS005G027082P08AtanH4 q11EdgeS005G027082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a40d3a7ad9baaa3c : q11EdgeS005G027082P08AtanH3 = N3.frac (62673907190344734630892471466292664192688977095) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanH3_exact : hsum (-q11EdgeS005G027082P08AtanDown ^ 2) 3 3 = q11EdgeS005G027082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge8 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (-193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P08AtanH3 = N3.frac (62673907190344734630892471466292664192688977095) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a40d3a7ad9baaa3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P08AtanH4 = N3.frac (829392661381949108195927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_086a532ff8507465
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-193759955900938823841 : Int) * (829392661381949108195927 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-17855898388214305096015884212160258307410623 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH4) = N3.frac (-17855898388214305096015884212160258307410623) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-17855898388214305096015884212160258307410623 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62673907190344734630892471466292664192688977095 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH4)) = N3.frac (62673907190344734630892471466292664192688977095) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62673907190344734630892471466292664192688977095 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62673907190344734630892471466292664192688977095 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH4)) = q11EdgeS005G027082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P08AtanDown ^ 2) 3 2 q11EdgeS005G027082P08AtanH4 q11EdgeS005G027082P08AtanH3 q11EdgeS005G027082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_396cd4ea96cea99d : q11EdgeS005G027082P08AtanH2 = N3.frac (33153935826462884584798973362154029114232017463143131229019174382424637) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanH2_exact : hsum (-q11EdgeS005G027082P08AtanDown ^ 2) 2 4 = q11EdgeS005G027082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge8 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (-193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P08AtanH2 = N3.frac (33153935826462884584798973362154029114232017463143131229019174382424637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_396cd4ea96cea99d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P08AtanH3 = N3.frac (62673907190344734630892471466292664192688977095) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a40d3a7ad9baaa3c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-193759955900938823841 : Int) * (62673907190344734630892471466292664192688977095 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-12143693493340728446157845010831175137788893085370813540094688921895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH3) = N3.frac (-12143693493340728446157845010831175137788893085370813540094688921895) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-12143693493340728446157845010831175137788893085370813540094688921895 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33153935826462884584798973362154029114232017463143131229019174382424637 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH3)) = N3.frac (33153935826462884584798973362154029114232017463143131229019174382424637) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33153935826462884584798973362154029114232017463143131229019174382424637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33153935826462884584798973362154029114232017463143131229019174382424637 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH3)) = q11EdgeS005G027082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P08AtanDown ^ 2) 2 3 q11EdgeS005G027082P08AtanH3 q11EdgeS005G027082P08AtanH2 q11EdgeS005G027082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a84cee93e51be8c : q11EdgeS005G027082P08AtanH1 = N3.frac (12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanH1_exact : hsum (-q11EdgeS005G027082P08AtanDown ^ 2) 1 5 = q11EdgeS005G027082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge8 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (-193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P08AtanH1 = N3.frac (12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2a84cee93e51be8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P08AtanH2 = N3.frac (33153935826462884584798973362154029114232017463143131229019174382424637) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_396cd4ea96cea99d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-193759955900938823841 : Int) * (33153935826462884584798973362154029114232017463143131229019174382424637 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-6423905143678004275514306283766080072565625895673292112722595138986202232149865000601370717 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH2) = N3.frac (-6423905143678004275514306283766080072565625895673292112722595138986202232149865000601370717) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-6423905143678004275514306283766080072565625895673292112722595138986202232149865000601370717 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH2)) = N3.frac (12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH2)) = q11EdgeS005G027082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P08AtanDown ^ 2) 1 4 q11EdgeS005G027082P08AtanH2 q11EdgeS005G027082P08AtanH1 q11EdgeS005G027082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a792df18825c889f : q11EdgeS005G027082P08AtanH0 = N3.frac (947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanH0_exact : hsum (-q11EdgeS005G027082P08AtanDown ^ 2) 0 6 = q11EdgeS005G027082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge8 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (-193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P08AtanH0 = N3.frac (947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a792df18825c889f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P08AtanH1 = N3.frac (12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2a84cee93e51be8c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-193759955900938823841 : Int) * (12528869898789400278587082521750471231859348427295147427580457382606030199845704515087923724009 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-809197759692678021042750523247887230518446589906965438971419468568065397644215631169949375768917832735463051099523 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH1) = N3.frac (-809197759692678021042750523247887230518446589906965438971419468568065397644215631169949375768917832735463051099523) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-809197759692678021042750523247887230518446589906965438971419468568065397644215631169949375768917832735463051099523 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH1)) = N3.frac (947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P08AtanDown ^ 2)) * q11EdgeS005G027082P08AtanH1)) = q11EdgeS005G027082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P08AtanDown ^ 2) 0 5 q11EdgeS005G027082P08AtanH1 q11EdgeS005G027082P08AtanH0 q11EdgeS005G027082P08AtanH1_exact hBridge33
theorem q11EdgeS005G027082P08AtanP0_exact : (q11EdgeS005G027082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b63a3c0c0b6c8288 : q11EdgeS005G027082P08AtanP1 = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanP1_exact : (q11EdgeS005G027082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P08AtanP1 = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b63a3c0c0b6c8288
  have hBridge2 : q11EdgeS005G027082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge10 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (193759955900938823841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P08AtanP0 * (q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193759955900938823841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (193759955900938823841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P08AtanP0 * (q11EdgeS005G027082P08AtanDown ^ 2)) = q11EdgeS005G027082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08AtanDown ^ 2) 0 q11EdgeS005G027082P08AtanP0 q11EdgeS005G027082P08AtanP1 q11EdgeS005G027082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63d232db6c6ce30d : q11EdgeS005G027082P08AtanP2 = N3.frac (37542920510733757742060938614004429993281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanP2_exact : (q11EdgeS005G027082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P08AtanP2 = N3.frac (37542920510733757742060938614004429993281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63d232db6c6ce30d
  have hBridge2 : q11EdgeS005G027082P08AtanP1 = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b63a3c0c0b6c8288
  have hBridge3 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge10 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193759955900938823841 : Int) * (193759955900938823841 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (37542920510733757742060938614004429993281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P08AtanP1 * (q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (37542920510733757742060938614004429993281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37542920510733757742060938614004429993281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (37542920510733757742060938614004429993281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P08AtanP1 * (q11EdgeS005G027082P08AtanDown ^ 2)) = q11EdgeS005G027082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08AtanDown ^ 2) 1 q11EdgeS005G027082P08AtanP1 q11EdgeS005G027082P08AtanP2 q11EdgeS005G027082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bab6c1ac96d1c0fb : q11EdgeS005G027082P08AtanP3 = N3.frac (7274314622552224565579255789133870615548428711665207672612321) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanP3_exact : (q11EdgeS005G027082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P08AtanP3 = N3.frac (7274314622552224565579255789133870615548428711665207672612321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bab6c1ac96d1c0fb
  have hBridge2 : q11EdgeS005G027082P08AtanP2 = N3.frac (37542920510733757742060938614004429993281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63d232db6c6ce30d
  have hBridge3 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge10 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37542920510733757742060938614004429993281 : Int) * (193759955900938823841 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (7274314622552224565579255789133870615548428711665207672612321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P08AtanP2 * (q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (7274314622552224565579255789133870615548428711665207672612321) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7274314622552224565579255789133870615548428711665207672612321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (7274314622552224565579255789133870615548428711665207672612321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P08AtanP2 * (q11EdgeS005G027082P08AtanDown ^ 2)) = q11EdgeS005G027082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08AtanDown ^ 2) 2 q11EdgeS005G027082P08AtanP2 q11EdgeS005G027082P08AtanP3 q11EdgeS005G027082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_327cce0cb1e40a18 : q11EdgeS005G027082P08AtanP4 = N3.frac (1409470880475273477268120204347150142974845547961030664374305166529908469705144961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanP4_exact : (q11EdgeS005G027082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P08AtanP4 = N3.frac (1409470880475273477268120204347150142974845547961030664374305166529908469705144961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_327cce0cb1e40a18
  have hBridge2 : q11EdgeS005G027082P08AtanP3 = N3.frac (7274314622552224565579255789133870615548428711665207672612321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bab6c1ac96d1c0fb
  have hBridge3 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge10 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7274314622552224565579255789133870615548428711665207672612321 : Int) * (193759955900938823841 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1409470880475273477268120204347150142974845547961030664374305166529908469705144961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P08AtanP3 * (q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (1409470880475273477268120204347150142974845547961030664374305166529908469705144961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1409470880475273477268120204347150142974845547961030664374305166529908469705144961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1409470880475273477268120204347150142974845547961030664374305166529908469705144961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P08AtanP3 * (q11EdgeS005G027082P08AtanDown ^ 2)) = q11EdgeS005G027082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08AtanDown ^ 2) 3 q11EdgeS005G027082P08AtanP3 q11EdgeS005G027082P08AtanP4 q11EdgeS005G027082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_68e37e5c4dbf1344 : q11EdgeS005G027082P08AtanP5 = N3.frac (273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanP5_exact : (q11EdgeS005G027082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P08AtanP5 = N3.frac (273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_68e37e5c4dbf1344
  have hBridge2 : q11EdgeS005G027082P08AtanP4 = N3.frac (1409470880475273477268120204347150142974845547961030664374305166529908469705144961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_327cce0cb1e40a18
  have hBridge3 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge10 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1409470880475273477268120204347150142974845547961030664374305166529908469705144961 : Int) * (193759955900938823841 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P08AtanP4 * (q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P08AtanP4 * (q11EdgeS005G027082P08AtanDown ^ 2)) = q11EdgeS005G027082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08AtanDown ^ 2) 4 q11EdgeS005G027082P08AtanP4 q11EdgeS005G027082P08AtanP5 q11EdgeS005G027082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb1a8344c9b8c1f9 : q11EdgeS005G027082P08AtanP6 = N3.frac (52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanP6_exact : (q11EdgeS005G027082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P08AtanP6 = N3.frac (52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cb1a8344c9b8c1f9
  have hBridge2 : q11EdgeS005G027082P08AtanP5 = N3.frac (273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_68e37e5c4dbf1344
  have hBridge3 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13919768529 : Int) * (13919768529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (193759955900938823841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P08AtanDown ^ 2) = (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanDown) := pow_two q11EdgeS005G027082P08AtanDown
  have hBridge10 : (q11EdgeS005G027082P08AtanDown ^ 2) = N3.frac (193759955900938823841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (273099015644546404861696071421657082790579664576871980111431594686623888159253126957374236229747815201 : Int) * (193759955900938823841 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P08AtanP5 * (q11EdgeS005G027082P08AtanDown ^ 2)) = N3.frac (52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P08AtanP5 * (q11EdgeS005G027082P08AtanDown ^ 2)) = q11EdgeS005G027082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P08AtanDown ^ 2) 5 q11EdgeS005G027082P08AtanP5 q11EdgeS005G027082P08AtanP6 q11EdgeS005G027082P08AtanP5_exact hBridge19
def q11EdgeS005G027082P08AtanSeries : QI := ⟨((12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199 : Rat) / (5005 * 2 ^ 494)), ((12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G027082P08AtanShifted : QI := ⟨((12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263 : Rat) / (477313995361328125 * 2 ^ 494)), ((2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS005G027082P08AtanPositive : QI := ⟨((5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251 : Rat) / (95462799072265625 * 2 ^ 494)), ((25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G027082P08AtanValue : QI := ⟨((-580845667999 : Rat) / 549755813888), ((-290422833999 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_27470eee81d75e6d : q11EdgeS005G027082P08AtanSeries.lo = N3.frac (12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fc0c21d7cf10eec : q11EdgeS005G027082P08AtanSeries.hi = N3.frac (12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanSeries_exact : atser q11EdgeS005G027082P08AtanRatio = q11EdgeS005G027082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P08AtanRatio q11EdgeS005G027082P08AtanDown q11EdgeS005G027082P08AtanUp q11EdgeS005G027082P08AtanH0 q11EdgeS005G027082P08AtanP6 q11EdgeS005G027082P08AtanSeries
    q11EdgeS005G027082P08AtanDown_exact q11EdgeS005G027082P08AtanUp_exact q11EdgeS005G027082P08AtanH0_exact q11EdgeS005G027082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P08AtanDown = N3.frac (13919768529) (274877906944) := by simp only [q11EdgeS005G027082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P08AtanUp = N3.frac (55679074117) (1099511627776) := by simp only [q11EdgeS005G027082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P08AtanH0 = N3.frac (947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a792df18825c889f
  have hBridge7 : q11EdgeS005G027082P08AtanP6 = N3.frac (52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cb1a8344c9b8c1f9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (13919768529 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13919768529 : Int) * (947301576341049478024421651886457819954212779605667845008534390571094614729007414705985832382399364774174022965658237 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (13186218669824231495036221603355309043484599270524588298977046746285717155186217274632033377516391771293138756846692775162223373 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanH0) = N3.frac (13186218669824231495036221603355309043484599270524588298977046746285717155186217274632033377516391771293138756846692775162223373) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13919768529 : Int) * (52915653227877113348346508544378525245972055176901814025651213464480408707355869486201957632013501665198762838228361007041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (736573644492881107865679543823069795582313797664889398597270559913535452461709802877465409584292903382322833485305857661060059212689 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanP6) = N3.frac (736573644492881107865679543823069795582313797664889398597270559913535452461709802877465409584292903382322833485305857661060059212689) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (736573644492881107865679543823069795582313797664889398597270559913535452461709802877465409584292903382322833485305857661060059212689 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (736573644492881107865679543823069795582313797664889398597270559913535452461709802877465409584292903382322833485305857661060059212689 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanP6) / (13 : Rat)) = N3.frac (736573644492881107865679543823069795582313797664889398597270559913535452461709802877465409584292903382322833485305857661060059212689) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13186218669824231495036221603355309043484599270524588298977046746285717155186217274632033377516391771293138756846692775162223373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (736573644492881107865679543823069795582313797664889398597270559913535452461709802877465409584292903382322833485305857661060059212689 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanH0) - ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanP6) / (13 : Rat))) = N3.frac (12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13186218669824231495036221603355309043484599270524588298977046746285717155186217274632033377516391771293138756846692775162223373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (736573644492881107865679543823069795582313797664889398597270559913535452461709802877465409584292903382322833485305857661060059212689 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (12952192673090925063658943565460011530235030616791235721230899504419392338079298621194685957525937944704238378476953700172597771533106120462169547539729 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanH0) + ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanP6) / (13 : Rat))) = N3.frac (12952192673090925063658943565460011530235030616791235721230899504419392338079298621194685957525937944704238378476953700172597771533106120462169547539729) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((55679074117 : Int) * 274877906944 - (13919768529 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082P08AtanUp - q11EdgeS005G027082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((12952192673090925063658943565460011530235030616791235721230899504419392338079298621194685957525937944704238378476953700172597771533106120462169547539729 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanH0) + ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P08AtanUp - q11EdgeS005G027082P08AtanDown)) = N3.frac (12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G027082P08AtanSeries.lo = N3.frac (12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_27470eee81d75e6d
  have hBridge52 : q11EdgeS005G027082P08AtanSeries.hi = N3.frac (12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7fc0c21d7cf10eec
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanH0) - ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanP6) / (13 : Rat))) = q11EdgeS005G027082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanH0) + ((q11EdgeS005G027082P08AtanDown * q11EdgeS005G027082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P08AtanUp - q11EdgeS005G027082P08AtanDown)) = q11EdgeS005G027082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9008d5edcc144cc3 : q11EdgeS005G027082P08AtanShifted.lo = N3.frac (12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b79718e186da32d3 : q11EdgeS005G027082P08AtanShifted.hi = N3.frac (2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanShifted_exact : atanS q11EdgeS005G027082P08AtanReduced = q11EdgeS005G027082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P08AtanReduced q11EdgeS005G027082P08AtanRatio q11EdgeS005G027082P08AtanIndex q11EdgeS005G027082P08AtanSeries q11EdgeS005G027082P08AtanShifted
    q11EdgeS005G027082P08AtanIndex_exact q11EdgeS005G027082P08AtanRatio_exact q11EdgeS005G027082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P08AtanSeries.lo = N3.frac (12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_27470eee81d75e6d
  have hBridge9 : q11EdgeS005G027082P08AtanSeries.hi = N3.frac (12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7fc0c21d7cf10eec
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (12952192673090924496497237305941558473661781873027493122849275302454555418180967487772387562009389729055872998571418095784015987847595721445923953769199 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G027082P08AtanSeries.lo) = N3.frac (12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (12952192673323746043825312364640770932377716229235394121886261225488759278680840997963169580325783462068871123797377151093516953648775924055847394149649 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G027082P08AtanSeries.hi) = N3.frac (2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P08AtanShifted.lo = N3.frac (12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9008d5edcc144cc3
  have hBridge21 : q11EdgeS005G027082P08AtanShifted.hi = N3.frac (2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b79718e186da32d3
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G027082P08AtanSeries.lo) = q11EdgeS005G027082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G027082P08AtanSeries.hi) = q11EdgeS005G027082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_005733fd3008c250 : q11EdgeS005G027082P08AtanPositive.lo = N3.frac (5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f1eaf0a118755a96 : q11EdgeS005G027082P08AtanPositive.hi = N3.frac (25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P08AtanPositive_exact : atanP q11EdgeS005G027082P08AtanMagnitude = q11EdgeS005G027082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P08AtanMagnitude q11EdgeS005G027082P08AtanReduced q11EdgeS005G027082P08AtanShifted q11EdgeS005G027082P08AtanPositive
    q11EdgeS005G027082P08AtanReduced_exact q11EdgeS005G027082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P08AtanMagnitude = N3.frac (15993989958593464110889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9035711206075000000000 < (15993989958593464110889 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082P08AtanShifted.lo = N3.frac (12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9008d5edcc144cc3
  have hBridge24 : q11EdgeS005G027082P08AtanShifted.hi = N3.frac (2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b79718e186da32d3
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) - (2510853848791065994495191342608192658178814829771910445051414974851680826570268359306028781333629272903470232244781315527675480953799845267530443511467183441644410381 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P08AtanShifted.hi) = N3.frac (5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (12554269243933126379452268927550704079506982552092353487255472891374839621398196384994744948308108270205364823880224929493732533913587382199691198647284099921861923263 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P08AtanShifted.lo) = N3.frac (25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082P08AtanPositive.lo = N3.frac (5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_005733fd3008c250
  have hBridge46 : q11EdgeS005G027082P08AtanPositive.hi = N3.frac (25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1eaf0a118755a96
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082P08AtanShifted.hi) = q11EdgeS005G027082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082P08AtanShifted.lo) = q11EdgeS005G027082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082P08AtanValue_exact : atanI q11EdgeS005G027082P08AtanArgument = q11EdgeS005G027082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P08AtanArgument q11EdgeS005G027082P08AtanMagnitude q11EdgeS005G027082P08AtanPositive q11EdgeS005G027082P08AtanValue
    q11EdgeS005G027082P08AtanMagnitude_exact q11EdgeS005G027082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P08AtanArgument = N3.frac (-15993989958593464110889) (9035711206075000000000) := by simp only [q11EdgeS005G027082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-15993989958593464110889 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P08AtanPositive.lo = N3.frac (5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_005733fd3008c250
  have hBridge10 : q11EdgeS005G027082P08AtanPositive.hi = N3.frac (25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1eaf0a118755a96
  have hBridge11 : (-q11EdgeS005G027082P08AtanPositive.hi) = N3.frac (-25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1161691335998 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16553563125095227120862785913685583000552774381361373401009859685887721684040127920279764200575682858437233432484310290560311866423478916870092610017089618899755859968 rfl
  have hInt14 : (-25793658780829902987356684569315620319071563360807097900655869436674605002565237586752267854202371210069543050936204802732367799623069095361585402175803141841227361857 : Int) * 1099511627776 < ((-1161691335998 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7859486084797805876113611172431287874871809531198283802193391224932568242198820405817317121038031697273600614801064940051746130880955251814254781982910381100244140031 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P08AtanPositive.hi)) = N3.frac (-1161691335998) 1099511627776 := root129_rdn_cert (-1161691335998 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P08AtanPositive.lo) = N3.frac (-5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251) (((95462799072265625 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1161691335996 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (-5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3310724551473029250683081099740771750616482789740902711582754550206877680393590737447843332617966917600153519326625242415631505032928906111984267242730122152167604223 rfl
  have hInt19 : (-5158731756161539878842186307555179188539917955721862961655428906845648441019215184132553489242227674825414261396890916361833751706246075014112818655845830742289099251 : Int) * 1099511627776 ≤ (-1161691335996 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1571885290505577348712198317482602424468433992771028729057895631957180304854198927771572931704775993542013290130449803706780094427957927624885211157269877847832395776 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P08AtanPositive.lo)) = N3.frac (-1161691335996) 1099511627776 := root129_rup_cert (-1161691335996 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P08AtanValue.lo = N3.frac (-580845667999) (549755813888) := by simp only [q11EdgeS005G027082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P08AtanValue.hi = N3.frac (-290422833999) (274877906944) := by simp only [q11EdgeS005G027082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1161691335998 : Int) * 549755813888 = (-580845667999 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P08AtanPositive.hi)) = q11EdgeS005G027082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1161691335996 : Int) * 274877906944 = (-290422833999 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P08AtanPositive.lo)) = q11EdgeS005G027082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P08 : EV := ⟨⟨((35336812149 : Rat) / 274877906944), ((141347248599 : Rat) / 1099511627776)⟩, ⟨((40262831443 : Rat) / 137438953472), ((322102651545 : Rat) / 1099511627776)⟩, ⟨((-580845667999 : Rat) / 549755813888), ((-290422833999 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G027082P08AtU_exact : edge q11EdgeS005G027082P08U q11EdgeS005G027082Y = q11EdgeS005G027082P08 := by
  refine q11Edge082_exact q11EdgeS005G027082P08U q11EdgeS005G027082Y q11EdgeS005G027082P08LogArgument q11EdgeS005G027082P08AtanArgument q11EdgeS005G027082P08LogValue q11EdgeS005G027082P08AtanValue q11EdgeS005G027082P08
    q11EdgeS005G027082P08LogArgument_exact q11EdgeS005G027082P08AtanArgument_exact q11EdgeS005G027082P08LogValue_exact q11EdgeS005G027082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P08U = N3.frac (-15993989958593464110889) (13704999256244439445000) := by simp only [q11EdgeS005G027082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (13704999256244439445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-15993989958593464110889 : Int) * 1 < (0 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P08LogValue.lo = N3.frac (40262831443) (68719476736) := by simp only [q11EdgeS005G027082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P08LogValue.hi = N3.frac (322102651545) (549755813888) := by simp only [q11EdgeS005G027082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (40262831443 : Int) * (137438953472 : Int) = (40262831443 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.lo) = N3.frac (40262831443) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (322102651545 : Int) * (1099511627776 : Int) = (322102651545 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.hi) = N3.frac (322102651545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P08AtanValue.lo = N3.frac (-580845667999) (549755813888) := by simp only [q11EdgeS005G027082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P08AtanValue.hi = N3.frac (-290422833999) (274877906944) := by simp only [q11EdgeS005G027082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((322102651545 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-777408976231 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.hi) - (1 : Rat)) = N3.frac (-777408976231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-15993989958593464110889 : Int) * (-777408976231 : Int) * (15068806040902192946720612024320000 : Int) = (12433871359559039015174058149279359 : Int) * 13704999256244439445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.hi) - (1 : Rat))) = N3.frac (12433871359559039015174058149279359) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-580845667999 : Int) * (23545009438909676479250956288 : Int) = (-16401105347933385380918515625 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P08AtanValue.lo) = N3.frac (-16401105347933385380918515625) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (15068806040902192946720612024320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((12433871359559039015174058149279359 : Int) * 23545009438909676479250956288 + (-16401105347933385380918515625 : Int) * 15068806040902192946720612024320000) * (15068806040902192946720612024320000 : Int) = (1937163936881672371386208149279359 : Int) * 15068806040902192946720612024320000 * 23545009438909676479250956288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P08AtanValue.lo)) = N3.frac (1937163936881672371386208149279359) (15068806040902192946720612024320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((40262831443 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-97176122029 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.lo) - (1 : Rat)) = N3.frac (-97176122029) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1883600755112774118340076503040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-15993989958593464110889 : Int) * (-97176122029 : Int) * (1883600755112774118340076503040000 : Int) = (1554233919946879125641581451673781 : Int) * 13704999256244439445000 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.lo) - (1 : Rat))) = N3.frac (1554233919946879125641581451673781) (1883600755112774118340076503040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-290422833999 : Int) * (11772504719454838239625478144 : Int) = (-8200552673952574391699765625 : Int) * 2740999851248887889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P08AtanValue.hi) = N3.frac (-8200552673952574391699765625) (11772504719454838239625478144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1883600755112774118340076503040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1883600755112774118340076503040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1554233919946879125641581451673781 : Int) * 11772504719454838239625478144 + (-8200552673952574391699765625 : Int) * 1883600755112774118340076503040000) * (1883600755112774118340076503040000 : Int) = (242145492114467222969618951673781 : Int) * 1883600755112774118340076503040000 * 11772504719454838239625478144 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P08AtanValue.hi)) = N3.frac (242145492114467222969618951673781) (1883600755112774118340076503040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15068806040902192946720612024320000 : Nat) := by decide +kernel
  have hInt79 : (141347248596 : Int) * 15068806040902192946720612024320000 ≤ (1937163936881672371386208149279359 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1937163936881672371386208149279359 : Int) * 1099511627776 < ((141347248596 : Int)+1) * 15068806040902192946720612024320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P08AtanValue.lo))) = N3.frac (141347248596) 1099511627776 := root129_rdn_cert (141347248596 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1883600755112774118340076503040000 : Nat) := by decide +kernel
  have hInt83 : ((141347248599 : Int)-1) * 1883600755112774118340076503040000 < (242145492114467222969618951673781 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (242145492114467222969618951673781 : Int) * 1099511627776 ≤ (141347248599 : Int) * 1883600755112774118340076503040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P08AtanValue.hi))) = N3.frac (141347248599) 1099511627776 := root129_rup_cert (141347248599 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P08.g.lo = N3.frac (35336812149) (274877906944) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (141347248596 : Int) * 274877906944 = (35336812149 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P08AtanValue.lo))) = q11EdgeS005G027082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P08.g.hi = N3.frac (141347248599) (1099511627776) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (141347248599 : Int) * 1099511627776 = (141347248599 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P08AtanValue.hi))) = q11EdgeS005G027082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P08.l.lo = N3.frac (40262831443) (137438953472) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (40262831443 : Int) * 137438953472 = (40262831443 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.lo) = q11EdgeS005G027082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P08.l.hi = N3.frac (322102651545) (1099511627776) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (322102651545 : Int) * 1099511627776 = (322102651545 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P08LogValue.hi) = q11EdgeS005G027082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P08.a.lo = N3.frac (-580845667999) (549755813888) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-580845667999 : Int) * 549755813888 = (-580845667999 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P08AtanValue.lo = q11EdgeS005G027082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P08.a.hi = N3.frac (-290422833999) (274877906944) := by simp only [q11EdgeS005G027082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-290422833999 : Int) * 274877906944 = (-290422833999 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P08AtanValue.hi = q11EdgeS005G027082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P08_exact : edge (q11EdgeS005G027082X - pinnedEdge 8) q11EdgeS005G027082Y = q11EdgeS005G027082P08 := by
  rw [q11EdgeS005G027082P08U_exact]
  exact q11EdgeS005G027082P08AtU_exact

end Li2Lean.P0.Q11Data
end
