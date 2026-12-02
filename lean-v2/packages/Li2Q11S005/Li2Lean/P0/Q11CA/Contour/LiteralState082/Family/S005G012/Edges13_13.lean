/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G012.Coordinates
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

def q11EdgeS005G012082F04U : Rat := ((4280342695459396812061 : Rat) / 800359831592118445000)
def q11EdgeS005G012082F04LogArgument : Rat := ((19120829135213935957879380169721809755067721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082F04AtanArgument : Rat := ((4280342695459396812061 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082F04U_exact : q11EdgeS005G012082X + frequencyEdge 4 = q11EdgeS005G012082F04U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 2 + (9 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (4280342695459396812061 : Int) * 800359831592118445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X + frequencyEdge 4) = N3.frac (4280342695459396812061) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082F04U = N3.frac (4280342695459396812061) (800359831592118445000) := by simp only [q11EdgeS005G012082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4280342695459396812061 : Int) * 800359831592118445000 = (4280342695459396812061 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X + frequencyEdge 4) = q11EdgeS005G012082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082F04LogArgument_exact : q11EdgeS005G012082F04U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082F04LogArgument := by
  have hBridge1 : q11EdgeS005G012082F04U = N3.frac (4280342695459396812061) (800359831592118445000) := by simp only [q11EdgeS005G012082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4280342695459396812061 : Int) * (4280342695459396812061 : Int) * (640575860026164198494969842909218025000000 : Int) = (18321333590572614602434223919721809755067721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F04U * q11EdgeS005G012082F04U) = N3.frac (18321333590572614602434223919721809755067721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04U ^ 2) = (q11EdgeS005G012082F04U * q11EdgeS005G012082F04U) := pow_two q11EdgeS005G012082F04U
  have hBridge8 : (q11EdgeS005G012082F04U ^ 2) = N3.frac (18321333590572614602434223919721809755067721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178829029482500000 : Int) * (178829029482500000 : Int) * (25623034401046567939798793716368721 : Int) = (31979821785652854217806250000000000 : Int) * 160071966318423689 * 160071966318423689 := by decide +kernel
  have hBridge14 : (q11EdgeS005G012082Y * q11EdgeS005G012082Y) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G012082Y ^ 2) = (q11EdgeS005G012082Y * q11EdgeS005G012082Y) := pow_two q11EdgeS005G012082Y
  have hBridge16 : (q11EdgeS005G012082Y ^ 2) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := hBridge15.trans hBridge14
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((18321333590572614602434223919721809755067721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (19120829135213935957879380169721809755067721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082F04U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (19120829135213935957879380169721809755067721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082F04LogArgument = N3.frac (19120829135213935957879380169721809755067721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19120829135213935957879380169721809755067721 : Int) * 640575860026164198494969842909218025000000 = (19120829135213935957879380169721809755067721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082F04U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082F04AtanArgument_exact : q11EdgeS005G012082F04U / q11EdgeS005G012082Y = q11EdgeS005G012082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G012082F04U = N3.frac (4280342695459396812061) (800359831592118445000) := by simp only [q11EdgeS005G012082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (4280342695459396812061 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (4280342695459396812061 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F04U / q11EdgeS005G012082Y) = N3.frac (4280342695459396812061) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082F04AtanArgument = N3.frac (4280342695459396812061) (894145147412500000000) := by simp only [q11EdgeS005G012082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4280342695459396812061 : Int) * 894145147412500000000 = (4280342695459396812061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F04U / q11EdgeS005G012082Y) = q11EdgeS005G012082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082F04LogK : Int := 5
def q11EdgeS005G012082F04LogDown : Rat := ((1025618864935 : Rat) / 1099511627776)
def q11EdgeS005G012082F04LogUp : Rat := ((128202358117 : Rat) / 137438953472)
def q11EdgeS005G012082F04LogY : Rat := ((-73892762841 : Rat) / 2125130492711)
theorem q11EdgeS005G012082F04LogK_exact : logRed q11EdgeS005G012082F04LogArgument = q11EdgeS005G012082F04LogK := by
  have hBridge1 : q11EdgeS005G012082F04LogArgument = N3.frac (19120829135213935957879380169721809755067721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (217219950573087312251391325603904007642681 : Int) * 19120829135213935957879380169721809755067721 + (-6483893351051307354189852182850778719115709 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082F04LogArgument.num = (19120829135213935957879380169721809755067721 : Int) ∧ q11EdgeS005G012082F04LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (217219950573087312251391325603904007642681) (-6483893351051307354189852182850778719115709) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 19120829135213935957879380169721809755067721 := by decide +kernel
  have hInt6 : (19120829135213935957879380169721809755067721 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 19120829135213935957879380169721809755067721 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 640575860026164198494969842909218025000000 := by decide +kernel
  have hInt9 : (640575860026164198494969842909218025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 640575860026164198494969842909218025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20498427520837254351839034973094976800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19120829135213935957879380169721809755067721 : Int) * 1 * (20498427520837254351839034973094976800000000 : Int) = (19120829135213935957879380169721809755067721 : Int) * 640575860026164198494969842909218025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F04LogArgument / pow2z (5 : Int)) = N3.frac (19120829135213935957879380169721809755067721) (20498427520837254351839034973094976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20498427520837254351839034973094976800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (19120829135213935957879380169721809755067721 : Int) * 3 ≤ (4 : Int) * 20498427520837254351839034973094976800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (20498427520837254351839034973094976800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 20498427520837254351839034973094976800000000 ≤ (19120829135213935957879380169721809755067721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 138 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19120829135213935957879380169721809755067721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G012082F04LogDown_exact : rdn (q11EdgeS005G012082F04LogArgument / pow2z q11EdgeS005G012082F04LogK) = q11EdgeS005G012082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogArgument = N3.frac (19120829135213935957879380169721809755067721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20498427520837254351839034973094976800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19120829135213935957879380169721809755067721 : Int) * 1 * (20498427520837254351839034973094976800000000 : Int) = (19120829135213935957879380169721809755067721 : Int) * 640575860026164198494969842909218025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F04LogArgument / pow2z q11EdgeS005G012082F04LogK) = N3.frac (19120829135213935957879380169721809755067721) (20498427520837254351839034973094976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20498427520837254351839034973094976800000000 : Nat) := by decide +kernel
  have hInt17 : (1025618864935 : Int) * 20498427520837254351839034973094976800000000 ≤ (19120829135213935957879380169721809755067721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (19120829135213935957879380169721809755067721 : Int) * 1099511627776 < ((1025618864935 : Int)+1) * 20498427520837254351839034973094976800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082F04LogArgument / pow2z q11EdgeS005G012082F04LogK)) = N3.frac (1025618864935) 1099511627776 := root129_rdn_cert (1025618864935 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F04LogDown = N3.frac (1025618864935) (1099511627776) := by simp only [q11EdgeS005G012082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1025618864935 : Int) * 1099511627776 = (1025618864935 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082F04LogArgument / pow2z q11EdgeS005G012082F04LogK)) = q11EdgeS005G012082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F04LogUp_exact : rup (q11EdgeS005G012082F04LogArgument / pow2z q11EdgeS005G012082F04LogK) = q11EdgeS005G012082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G012082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogArgument = N3.frac (19120829135213935957879380169721809755067721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (20498427520837254351839034973094976800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19120829135213935957879380169721809755067721 : Int) * 1 * (20498427520837254351839034973094976800000000 : Int) = (19120829135213935957879380169721809755067721 : Int) * 640575860026164198494969842909218025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F04LogArgument / pow2z q11EdgeS005G012082F04LogK) = N3.frac (19120829135213935957879380169721809755067721) (20498427520837254351839034973094976800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20498427520837254351839034973094976800000000 : Nat) := by decide +kernel
  have hInt17 : ((1025618864936 : Int)-1) * 20498427520837254351839034973094976800000000 < (19120829135213935957879380169721809755067721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (19120829135213935957879380169721809755067721 : Int) * 1099511627776 ≤ (1025618864936 : Int) * 20498427520837254351839034973094976800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082F04LogArgument / pow2z q11EdgeS005G012082F04LogK)) = N3.frac (1025618864936) 1099511627776 := root129_rup_cert (1025618864936 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082F04LogUp = N3.frac (128202358117) (137438953472) := by simp only [q11EdgeS005G012082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1025618864936 : Int) * 137438953472 = (128202358117 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082F04LogArgument / pow2z q11EdgeS005G012082F04LogK)) = q11EdgeS005G012082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082F04LogY_exact : logCoordinate q11EdgeS005G012082F04LogDown = q11EdgeS005G012082F04LogY := by
  have hBridge1 : q11EdgeS005G012082F04LogDown = N3.frac (1025618864935) (1099511627776) := by simp only [q11EdgeS005G012082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1025618864935 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-73892762841 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082F04LogDown - (1 : Rat)) = N3.frac (-73892762841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1025618864935 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2125130492711 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082F04LogDown + (1 : Rat)) = N3.frac (2125130492711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-73892762841 : Int) * 1099511627776 * (2125130492711 : Int) = (-73892762841 : Int) * 1099511627776 * (2125130492711 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082F04LogDown - (1 : Rat)) / (q11EdgeS005G012082F04LogDown + (1 : Rat))) = N3.frac (-73892762841) (2125130492711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082F04LogDown = ((q11EdgeS005G012082F04LogDown - (1 : Rat)) / (q11EdgeS005G012082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082F04LogDown = N3.frac (-73892762841) (2125130492711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-73892762841 : Int) * 2125130492711 = (-73892762841 : Int) * 2125130492711 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082F04LogDown = q11EdgeS005G012082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082F04LogH0 : Rat := ((723588861843958495823909378630578580894363742960265373439697319243935571898541961999783808865138557498541586424290351244293452 : Rat) / 723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385)
def q11EdgeS005G012082F04LogH1 : Rat := ((160273142450829407702996847513769434044209684512102803045119754173900378420090468778023318897379380321 : Rat) / 480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555)
def q11EdgeS005G012082F04LogH2 : Rat := ((7098712426943746773895646704143946650750217800718421584005416782495778157152 : Rat) / 35462908109195638447994561206380208346545385404331914468321255575920273787985)
def q11EdgeS005G012082F04LogH3 : Rat := ((224565840992252867085178990031406482275848969574231 : Rat) / 1570482627503375051489799044402678526884439744086957)
def q11EdgeS005G012082F04LogH4 : Rat := ((49727116985153560298946260 : Rat) / 447101781493959664788822579)
def q11EdgeS005G012082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F04LogP1 : Rat := ((5460140400276270391281 : Rat) / 4516179611050097624129521)
def q11EdgeS005G012082F04LogP2 : Rat := ((29813133190729110249590717033898556840820961 : Rat) / 20395878279264611058309078498736084764732983689441)
def q11EdgeS005G012082F04LogP3 : Rat := ((162783892993517406301759656832089094673323404362199226128736441041 : Rat) / 92111449634274385579206652484104437263754247803459518099535728768624087761)
def q11EdgeS005G012082F04LogP4 : Rat := ((888822910648153698063015981594497077777059461525632337230049205128443571844520456963521 : Rat) / 415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481)
def q11EdgeS005G012082F04LogP5 : Rat := ((4853097883121129645507558030433866469082532561032230067177505369927194173360286803148997239889520867813460401 : Rat) / 1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601)
def q11EdgeS005G012082F04LogP6 : Rat := ((26498595818124925322168363399999485716953664966414682251609408255467560288440370314217396830701618517398401750662739783902869163681 : Rat) / 8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121)
theorem q11EdgeS005G012082F04LogH6_exact : hsum (q11EdgeS005G012082F04LogY ^ 2) 6 0 = q11EdgeS005G012082F04LogH6 := by
  have hBridge1 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge8 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082F04LogH5_exact : hsum (q11EdgeS005G012082F04LogY ^ 2) 5 1 = q11EdgeS005G012082F04LogH5 := by
  have hBridge1 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge8 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5460140400276270391281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4516179611050097624129521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH6)) = q11EdgeS005G012082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 5 0 q11EdgeS005G012082F04LogH6 q11EdgeS005G012082F04LogH5 q11EdgeS005G012082F04LogH6_exact hBridge32
theorem q11EdgeS005G012082F04LogH4_exact : hsum (q11EdgeS005G012082F04LogY ^ 2) 4 2 = q11EdgeS005G012082F04LogH4 := by
  have hBridge1 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge8 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogH4 = N3.frac (49727116985153560298946260) (447101781493959664788822579) := by simp only [q11EdgeS005G012082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49677975721551073865424731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5460140400276270391281 : Int) * (1 : Int) * (49677975721551073865424731 : Int) = (5460140400276270391281 : Int) * 4516179611050097624129521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH5) = N3.frac (5460140400276270391281) (49677975721551073865424731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49677975721551073865424731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (447101781493959664788822579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49677975721551073865424731 + (5460140400276270391281 : Int) * 9) * (447101781493959664788822579 : Int) = (49727116985153560298946260 : Int) * 9 * 49677975721551073865424731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH5)) = N3.frac (49727116985153560298946260) (447101781493959664788822579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (447101781493959664788822579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (447101781493959664788822579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (49727116985153560298946260 : Int) * 447101781493959664788822579 = (49727116985153560298946260 : Int) * 447101781493959664788822579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH5)) = q11EdgeS005G012082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 4 1 q11EdgeS005G012082F04LogH5 q11EdgeS005G012082F04LogH4 q11EdgeS005G012082F04LogH5_exact hBridge32
theorem q11EdgeS005G012082F04LogH3_exact : hsum (q11EdgeS005G012082F04LogY ^ 2) 3 3 = q11EdgeS005G012082F04LogH3 := by
  have hBridge1 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge8 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogH3 = N3.frac (224565840992252867085178990031406482275848969574231) (1570482627503375051489799044402678526884439744086957) := by simp only [q11EdgeS005G012082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F04LogH4 = N3.frac (49727116985153560298946260) (447101781493959664788822579) := by simp only [q11EdgeS005G012082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (447101781493959664788822579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (224354661071910721641399863486096932412062820583851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5460140400276270391281 : Int) * (49727116985153560298946260 : Int) * (224354661071910721641399863486096932412062820583851 : Int) = (30168560048877920539875220758507123398021284340 : Int) * 4516179611050097624129521 * 447101781493959664788822579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH4) = N3.frac (30168560048877920539875220758507123398021284340) (224354661071910721641399863486096932412062820583851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (224354661071910721641399863486096932412062820583851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1570482627503375051489799044402678526884439744086957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 224354661071910721641399863486096932412062820583851 + (30168560048877920539875220758507123398021284340 : Int) * 7) * (1570482627503375051489799044402678526884439744086957 : Int) = (224565840992252867085178990031406482275848969574231 : Int) * 7 * 224354661071910721641399863486096932412062820583851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH4)) = N3.frac (224565840992252867085178990031406482275848969574231) (1570482627503375051489799044402678526884439744086957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1570482627503375051489799044402678526884439744086957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1570482627503375051489799044402678526884439744086957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (224565840992252867085178990031406482275848969574231 : Int) * 1570482627503375051489799044402678526884439744086957 = (224565840992252867085178990031406482275848969574231 : Int) * 1570482627503375051489799044402678526884439744086957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH4)) = q11EdgeS005G012082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 3 2 q11EdgeS005G012082F04LogH4 q11EdgeS005G012082F04LogH3 q11EdgeS005G012082F04LogH4_exact hBridge32
theorem q11EdgeS005G012082F04LogH2_exact : hsum (q11EdgeS005G012082F04LogY ^ 2) 2 4 = q11EdgeS005G012082F04LogH2 := by
  have hBridge1 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge8 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogH2 = N3.frac (7098712426943746773895646704143946650750217800718421584005416782495778157152) (35462908109195638447994561206380208346545385404331914468321255575920273787985) := by simp only [q11EdgeS005G012082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F04LogH3 = N3.frac (224565840992252867085178990031406482275848969574231) (1570482627503375051489799044402678526884439744086957) := by simp only [q11EdgeS005G012082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1570482627503375051489799044402678526884439744086957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7092581621839127689598912241276041669309077080866382893664251115184054757597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5460140400276270391281 : Int) * (224565840992252867085178990031406482275848969574231 : Int) * (7092581621839127689598912241276041669309077080866382893664251115184054757597 : Int) = (1226161020923816859346892573580996288228143970407738068233133462344679911 : Int) * 4516179611050097624129521 * 1570482627503375051489799044402678526884439744086957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH3) = N3.frac (1226161020923816859346892573580996288228143970407738068233133462344679911) (7092581621839127689598912241276041669309077080866382893664251115184054757597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7092581621839127689598912241276041669309077080866382893664251115184054757597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35462908109195638447994561206380208346545385404331914468321255575920273787985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7092581621839127689598912241276041669309077080866382893664251115184054757597 + (1226161020923816859346892573580996288228143970407738068233133462344679911 : Int) * 5) * (35462908109195638447994561206380208346545385404331914468321255575920273787985 : Int) = (7098712426943746773895646704143946650750217800718421584005416782495778157152 : Int) * 5 * 7092581621839127689598912241276041669309077080866382893664251115184054757597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH3)) = N3.frac (7098712426943746773895646704143946650750217800718421584005416782495778157152) (35462908109195638447994561206380208346545385404331914468321255575920273787985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35462908109195638447994561206380208346545385404331914468321255575920273787985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35462908109195638447994561206380208346545385404331914468321255575920273787985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7098712426943746773895646704143946650750217800718421584005416782495778157152 : Int) * 35462908109195638447994561206380208346545385404331914468321255575920273787985 = (7098712426943746773895646704143946650750217800718421584005416782495778157152 : Int) * 35462908109195638447994561206380208346545385404331914468321255575920273787985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH3)) = q11EdgeS005G012082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 2 3 q11EdgeS005G012082F04LogH3 q11EdgeS005G012082F04LogH2 q11EdgeS005G012082F04LogH3_exact hBridge32
theorem q11EdgeS005G012082F04LogH1_exact : hsum (q11EdgeS005G012082F04LogY ^ 2) 1 5 = q11EdgeS005G012082F04LogH1 := by
  have hBridge1 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge8 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogH1 = N3.frac (160273142450829407702996847513769434044209684512102803045119754173900378420090468778023318897379380321) (480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555) := by simp only [q11EdgeS005G012082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F04LogH2 = N3.frac (7098712426943746773895646704143946650750217800718421584005416782495778157152) (35462908109195638447994561206380208346545385404331914468321255575920273787985) := by simp only [q11EdgeS005G012082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35462908109195638447994561206380208346545385404331914468321255575920273787985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (160156862551292511409954946517764563417385217489979246580602572915079795109737388447491298028933605185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5460140400276270391281 : Int) * (7098712426943746773895646704143946650750217800718421584005416782495778157152 : Int) * (160156862551292511409954946517764563417385217489979246580602572915079795109737388447491298028933605185 : Int) = (38759966512298764347300332001623542274822340707852154839060419606861103451026776844006956148591712 : Int) * 4516179611050097624129521 * 35462908109195638447994561206380208346545385404331914468321255575920273787985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH2) = N3.frac (38759966512298764347300332001623542274822340707852154839060419606861103451026776844006956148591712) (160156862551292511409954946517764563417385217489979246580602572915079795109737388447491298028933605185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (160156862551292511409954946517764563417385217489979246580602572915079795109737388447491298028933605185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 160156862551292511409954946517764563417385217489979246580602572915079795109737388447491298028933605185 + (38759966512298764347300332001623542274822340707852154839060419606861103451026776844006956148591712 : Int) * 3) * (480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555 : Int) = (160273142450829407702996847513769434044209684512102803045119754173900378420090468778023318897379380321 : Int) * 3 * 160156862551292511409954946517764563417385217489979246580602572915079795109737388447491298028933605185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH2)) = N3.frac (160273142450829407702996847513769434044209684512102803045119754173900378420090468778023318897379380321) (480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (160273142450829407702996847513769434044209684512102803045119754173900378420090468778023318897379380321 : Int) * 480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555 = (160273142450829407702996847513769434044209684512102803045119754173900378420090468778023318897379380321 : Int) * 480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH2)) = q11EdgeS005G012082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 1 4 q11EdgeS005G012082F04LogH2 q11EdgeS005G012082F04LogH1 q11EdgeS005G012082F04LogH2_exact hBridge32
theorem q11EdgeS005G012082F04LogH0_exact : hsum (q11EdgeS005G012082F04LogY ^ 2) 0 6 = q11EdgeS005G012082F04LogH0 := by
  have hBridge1 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge8 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082F04LogH0 = N3.frac (723588861843958495823909378630578580894363742960265373439697319243935571898541961999783808865138557498541586424290351244293452) (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385) := by simp only [q11EdgeS005G012082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082F04LogH1 = N3.frac (160273142450829407702996847513769434044209684512102803045119754173900378420090468778023318897379380321) (480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555) := by simp only [q11EdgeS005G012082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5460140400276270391281 : Int) * (160273142450829407702996847513769434044209684512102803045119754173900378420090468778023318897379380321 : Int) * (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 : Int) = (291704620058335795427976793317220152536287752684799511884156533193451398189983376897952039351462608287726103762261327127067 : Int) * 4516179611050097624129521 * 480470587653877534229864839553293690252155652469937739741807718745239385329212165342473894086800815555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH1) = N3.frac (291704620058335795427976793317220152536287752684799511884156533193451398189983376897952039351462608287726103762261327127067) (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 + (291704620058335795427976793317220152536287752684799511884156533193451398189983376897952039351462608287726103762261327127067 : Int) * 1) * (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 : Int) = (723588861843958495823909378630578580894363742960265373439697319243935571898541961999783808865138557498541586424290351244293452 : Int) * 1 * 723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH1)) = N3.frac (723588861843958495823909378630578580894363742960265373439697319243935571898541961999783808865138557498541586424290351244293452) (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (723588861843958495823909378630578580894363742960265373439697319243935571898541961999783808865138557498541586424290351244293452 : Int) * 723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 = (723588861843958495823909378630578580894363742960265373439697319243935571898541961999783808865138557498541586424290351244293452 : Int) * 723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082F04LogY ^ 2) * q11EdgeS005G012082F04LogH1)) = q11EdgeS005G012082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 0 5 q11EdgeS005G012082F04LogH1 q11EdgeS005G012082F04LogH0 q11EdgeS005G012082F04LogH1_exact hBridge32
theorem q11EdgeS005G012082F04LogP0_exact : (q11EdgeS005G012082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F04LogP0 := by
  have hBridge1 : q11EdgeS005G012082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082F04LogP1_exact : (q11EdgeS005G012082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F04LogP1 := by
  have hBridge1 : q11EdgeS005G012082F04LogP1 = N3.frac (5460140400276270391281) (4516179611050097624129521) := by simp only [q11EdgeS005G012082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge10 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5460140400276270391281 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 1 * 4516179611050097624129521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F04LogP0 * (q11EdgeS005G012082F04LogY ^ 2)) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5460140400276270391281 : Int) * 4516179611050097624129521 = (5460140400276270391281 : Int) * 4516179611050097624129521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F04LogP0 * (q11EdgeS005G012082F04LogY ^ 2)) = q11EdgeS005G012082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 0 q11EdgeS005G012082F04LogP0 q11EdgeS005G012082F04LogP1 q11EdgeS005G012082F04LogP0_exact hBridge19
theorem q11EdgeS005G012082F04LogP2_exact : (q11EdgeS005G012082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F04LogP2 := by
  have hBridge1 : q11EdgeS005G012082F04LogP2 = N3.frac (29813133190729110249590717033898556840820961) (20395878279264611058309078498736084764732983689441) := by simp only [q11EdgeS005G012082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F04LogP1 = N3.frac (5460140400276270391281) (4516179611050097624129521) := by simp only [q11EdgeS005G012082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge10 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge9.trans hBridge8
  have hInt11 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20395878279264611058309078498736084764732983689441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5460140400276270391281 : Int) * (5460140400276270391281 : Int) * (20395878279264611058309078498736084764732983689441 : Int) = (29813133190729110249590717033898556840820961 : Int) * 4516179611050097624129521 * 4516179611050097624129521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F04LogP1 * (q11EdgeS005G012082F04LogY ^ 2)) = N3.frac (29813133190729110249590717033898556840820961) (20395878279264611058309078498736084764732983689441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20395878279264611058309078498736084764732983689441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20395878279264611058309078498736084764732983689441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29813133190729110249590717033898556840820961 : Int) * 20395878279264611058309078498736084764732983689441 = (29813133190729110249590717033898556840820961 : Int) * 20395878279264611058309078498736084764732983689441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F04LogP1 * (q11EdgeS005G012082F04LogY ^ 2)) = q11EdgeS005G012082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 1 q11EdgeS005G012082F04LogP1 q11EdgeS005G012082F04LogP2 q11EdgeS005G012082F04LogP1_exact hBridge19
theorem q11EdgeS005G012082F04LogP3_exact : (q11EdgeS005G012082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F04LogP3 := by
  have hBridge1 : q11EdgeS005G012082F04LogP3 = N3.frac (162783892993517406301759656832089094673323404362199226128736441041) (92111449634274385579206652484104437263754247803459518099535728768624087761) := by simp only [q11EdgeS005G012082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F04LogP2 = N3.frac (29813133190729110249590717033898556840820961) (20395878279264611058309078498736084764732983689441) := by simp only [q11EdgeS005G012082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge10 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge9.trans hBridge8
  have hInt11 : (20395878279264611058309078498736084764732983689441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (92111449634274385579206652484104437263754247803459518099535728768624087761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29813133190729110249590717033898556840820961 : Int) * (5460140400276270391281 : Int) * (92111449634274385579206652484104437263754247803459518099535728768624087761 : Int) = (162783892993517406301759656832089094673323404362199226128736441041 : Int) * 20395878279264611058309078498736084764732983689441 * 4516179611050097624129521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F04LogP2 * (q11EdgeS005G012082F04LogY ^ 2)) = N3.frac (162783892993517406301759656832089094673323404362199226128736441041) (92111449634274385579206652484104437263754247803459518099535728768624087761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92111449634274385579206652484104437263754247803459518099535728768624087761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (92111449634274385579206652484104437263754247803459518099535728768624087761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (162783892993517406301759656832089094673323404362199226128736441041 : Int) * 92111449634274385579206652484104437263754247803459518099535728768624087761 = (162783892993517406301759656832089094673323404362199226128736441041 : Int) * 92111449634274385579206652484104437263754247803459518099535728768624087761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F04LogP2 * (q11EdgeS005G012082F04LogY ^ 2)) = q11EdgeS005G012082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 2 q11EdgeS005G012082F04LogP2 q11EdgeS005G012082F04LogP3 q11EdgeS005G012082F04LogP2_exact hBridge19
theorem q11EdgeS005G012082F04LogP4_exact : (q11EdgeS005G012082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F04LogP4 := by
  have hBridge1 : q11EdgeS005G012082F04LogP4 = N3.frac (888822910648153698063015981594497077777059461525632337230049205128443571844520456963521) (415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481) := by simp only [q11EdgeS005G012082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F04LogP3 = N3.frac (162783892993517406301759656832089094673323404362199226128736441041) (92111449634274385579206652484104437263754247803459518099535728768624087761) := by simp only [q11EdgeS005G012082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge10 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge9.trans hBridge8
  have hInt11 : (92111449634274385579206652484104437263754247803459518099535728768624087761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (162783892993517406301759656832089094673323404362199226128736441041 : Int) * (5460140400276270391281 : Int) * (415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481 : Int) = (888822910648153698063015981594497077777059461525632337230049205128443571844520456963521 : Int) * 92111449634274385579206652484104437263754247803459518099535728768624087761 * 4516179611050097624129521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F04LogP3 * (q11EdgeS005G012082F04LogY ^ 2)) = N3.frac (888822910648153698063015981594497077777059461525632337230049205128443571844520456963521) (415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (888822910648153698063015981594497077777059461525632337230049205128443571844520456963521 : Int) * 415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481 = (888822910648153698063015981594497077777059461525632337230049205128443571844520456963521 : Int) * 415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F04LogP3 * (q11EdgeS005G012082F04LogY ^ 2)) = q11EdgeS005G012082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 3 q11EdgeS005G012082F04LogP3 q11EdgeS005G012082F04LogP4 q11EdgeS005G012082F04LogP3_exact hBridge19
theorem q11EdgeS005G012082F04LogP5_exact : (q11EdgeS005G012082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F04LogP5 := by
  have hBridge1 : q11EdgeS005G012082F04LogP5 = N3.frac (4853097883121129645507558030433866469082532561032230067177505369927194173360286803148997239889520867813460401) (1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601) := by simp only [q11EdgeS005G012082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F04LogP4 = N3.frac (888822910648153698063015981594497077777059461525632337230049205128443571844520456963521) (415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481) := by simp only [q11EdgeS005G012082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge10 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge9.trans hBridge8
  have hInt11 : (415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (888822910648153698063015981594497077777059461525632337230049205128443571844520456963521 : Int) * (5460140400276270391281 : Int) * (1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601 : Int) = (4853097883121129645507558030433866469082532561032230067177505369927194173360286803148997239889520867813460401 : Int) * 415991850782577951714168692253933930954247318155790250858707981597609857427889320642834540334892481 * 4516179611050097624129521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F04LogP4 * (q11EdgeS005G012082F04LogY ^ 2)) = N3.frac (4853097883121129645507558030433866469082532561032230067177505369927194173360286803148997239889520867813460401) (1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4853097883121129645507558030433866469082532561032230067177505369927194173360286803148997239889520867813460401 : Int) * 1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601 = (4853097883121129645507558030433866469082532561032230067177505369927194173360286803148997239889520867813460401 : Int) * 1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F04LogP4 * (q11EdgeS005G012082F04LogY ^ 2)) = q11EdgeS005G012082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 4 q11EdgeS005G012082F04LogP4 q11EdgeS005G012082F04LogP5 q11EdgeS005G012082F04LogP4_exact hBridge19
theorem q11EdgeS005G012082F04LogP6_exact : (q11EdgeS005G012082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F04LogP6 := by
  have hBridge1 : q11EdgeS005G012082F04LogP6 = N3.frac (26498595818124925322168363399999485716953664966414682251609408255467560288440370314217396830701618517398401750662739783902869163681) (8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121) := by simp only [q11EdgeS005G012082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082F04LogP5 = N3.frac (4853097883121129645507558030433866469082532561032230067177505369927194173360286803148997239889520867813460401) (1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601) := by simp only [q11EdgeS005G012082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge10 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge9.trans hBridge8
  have hInt11 : (1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4853097883121129645507558030433866469082532561032230067177505369927194173360286803148997239889520867813460401 : Int) * (5460140400276270391281 : Int) * (8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121 : Int) = (26498595818124925322168363399999485716953664966414682251609408255467560288440370314217396830701618517398401750662739783902869163681 : Int) * 1878693914867273142931120524252626911017733649889819672539774448599330183117797347072430796950096350364295741092280753031601 * 4516179611050097624129521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082F04LogP5 * (q11EdgeS005G012082F04LogY ^ 2)) = N3.frac (26498595818124925322168363399999485716953664966414682251609408255467560288440370314217396830701618517398401750662739783902869163681) (8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26498595818124925322168363399999485716953664966414682251609408255467560288440370314217396830701618517398401750662739783902869163681 : Int) * 8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121 = (26498595818124925322168363399999485716953664966414682251609408255467560288440370314217396830701618517398401750662739783902869163681 : Int) * 8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082F04LogP5 * (q11EdgeS005G012082F04LogY ^ 2)) = q11EdgeS005G012082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04LogY ^ 2) 5 q11EdgeS005G012082F04LogP5 q11EdgeS005G012082F04LogP6 q11EdgeS005G012082F04LogP5_exact hBridge19
def q11EdgeS005G012082F04LogPositive : QI := ⟨((3734124003991 : Rat) / 1099511627776), ((3734124003993 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F04LogPositive_exact : logPos q11EdgeS005G012082F04LogArgument q11EdgeS005G012082F04LogK = q11EdgeS005G012082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082F04LogArgument q11EdgeS005G012082F04LogK q11EdgeS005G012082F04LogDown q11EdgeS005G012082F04LogUp q11EdgeS005G012082F04LogY q11EdgeS005G012082F04LogH0 q11EdgeS005G012082F04LogP6 q11EdgeS005G012082F04LogPositive
    q11EdgeS005G012082F04LogDown_exact q11EdgeS005G012082F04LogUp_exact q11EdgeS005G012082F04LogY_exact q11EdgeS005G012082F04LogH0_exact q11EdgeS005G012082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F04LogDown = N3.frac (1025618864935) (1099511627776) := by simp only [q11EdgeS005G012082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F04LogUp = N3.frac (128202358117) (137438953472) := by simp only [q11EdgeS005G012082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F04LogY = N3.frac (-73892762841) (2125130492711) := by simp only [q11EdgeS005G012082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082F04LogH0 = N3.frac (723588861843958495823909378630578580894363742960265373439697319243935571898541961999783808865138557498541586424290351244293452) (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385) := by simp only [q11EdgeS005G012082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F04LogP6 = N3.frac (26498595818124925322168363399999485716953664966414682251609408255467560288440370314217396830701618517398401750662739783902869163681) (8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121) := by simp only [q11EdgeS005G012082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1025618864935 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2125130492711 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-73892762841 : Int) * 1 < (0 : Int) * 2125130492711 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082F04LogY) = N3.frac (73892762841) (2125130492711) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-73892762841) (2125130492711))
  have hInt18 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-73892762841 : Int) * (723588861843958495823909378630578580894363742960265373439697319243935571898541961999783808865138557498541586424290351244293452 : Int) * (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 : Int) = (-53467980162624739080563224612625016428641553732151972526003854425715596641782665311736859081743356781844575649025992126219165303245217132 : Int) * 2125130492711 * 723297157223900160028481401837261360741827455207580573927813162710742120500351978622885856825787094890253860320528089917166385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0) = N3.frac (-53467980162624739080563224612625016428641553732151972526003854425715596641782665311736859081743356781844575649025992126219165303245217132) (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-53467980162624739080563224612625016428641553732151972526003854425715596641782665311736859081743356781844575649025992126219165303245217132 : Int) * (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 : Int) = (-106935960325249478161126449225250032857283107464303945052007708851431193283565330623473718163486713563689151298051984252438330606490434264 : Int) * 1 * 1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) = N3.frac (-106935960325249478161126449225250032857283107464303945052007708851431193283565330623473718163486713563689151298051984252438330606490434264) (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18030710369576768359762293675028610320237866480620076454210552649034227015368893814623980964847440741916907071783768422600842128353690483485033589588112070641031 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (73892762841 : Int) * (26498595818124925322168363399999485716953664966414682251609408255467560288440370314217396830701618517398401750662739783902869163681 : Int) * (18030710369576768359762293675028610320237866480620076454210552649034227015368893814623980964847440741916907071783768422600842128353690483485033589588112070641031 : Int) = (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721 : Int) * 2125130492711 * 8484519153727466840874854263380730287396472614483188369457081658753142560431253486601122909243938491022539431271189386786619254037038302429429993121 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) = N3.frac (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721) (18030710369576768359762293675028610320237866480620076454210552649034227015368893814623980964847440741916907071783768422600842128353690483485033589588112070641031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2125130492711 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-73892762841 : Int) * (-73892762841 : Int) * (4516179611050097624129521 : Int) = (5460140400276270391281 : Int) * 2125130492711 * 2125130492711 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) = N3.frac (5460140400276270391281) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082F04LogY ^ 2) = (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogY) := pow_two q11EdgeS005G012082F04LogY
  have hBridge39 : (q11EdgeS005G012082F04LogY ^ 2) = N3.frac (5460140400276270391281) (4516179611050097624129521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4516179611050097624129521 - (5460140400276270391281 : Int) * 1) * (4516179611050097624129521 : Int) = (4510719470649821353738240 : Int) * 1 * 4516179611050097624129521 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2)) = N3.frac (4510719470649821353738240) (4516179611050097624129521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18030710369576768359762293675028610320237866480620076454210552649034227015368893814623980964847440741916907071783768422600842128353690483485033589588112070641031 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4516179611050097624129521 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (18008910924334661425584053782190710062408584883257542061059459856931436741878485328523867196937798391002343897139048901523584530385177057473546439992913050992640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4510719470649821353738240 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721 : Int) * 4516179611050097624129521 * (18008910924334661425584053782190710062408584883257542061059459856931436741878485328523867196937798391002343897139048901523584530385177057473546439992913050992640 : Int) = (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721 : Int) * 18030710369576768359762293675028610320237866480620076454210552649034227015368893814623980964847440741916907071783768422600842128353690483485033589588112070641031 * (4510719470649821353738240 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))) = N3.frac (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721) (18008910924334661425584053782190710062408584883257542061059459856931436741878485328523867196937798391002343897139048901523584530385177057473546439992913050992640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18008910924334661425584053782190710062408584883257542061059459856931436741878485328523867196937798391002343897139048901523584530385177057473546439992913050992640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721 : Int) * (9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320 : Int) = (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721 : Int) * 1 * 18008910924334661425584053782190710062408584883257542061059459856931436741878485328523867196937798391002343897139048901523584530385177057473546439992913050992640 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2)))) = N3.frac (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721) (9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G012082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G012082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G012082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((128202358117 : Int) * 1099511627776 - (1025618864935 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082F04LogUp - q11EdgeS005G012082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1025618864935 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1025618864935 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1025618864935 : Int) = (1 : Int) * 1099511627776 * (1025618864935 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F04LogUp - q11EdgeS005G012082F04LogDown) / q11EdgeS005G012082F04LogDown) = N3.frac (1) (1025618864935) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (99049010083840637840712295802048905343247216857916481335827029213122902080331669306881269583157891150512891434264768958379714917118473816104505419961021780459520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-106935960325249478161126449225250032857283107464303945052007708851431193283565330623473718163486713563689151298051984252438330606490434264 : Int) * 9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320 - (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721 : Int) * 1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735) * (99049010083840637840712295802048905343247216857916481335827029213122902080331669306881269583157891150512891434264768958379714917118473816104505419961021780459520 : Int) = (-6890830262167708939404102034262143592199966535796228936466784272377026231563613883337469420626095879020604426807205912561954012566076879723403560289304113398579 : Int) * 1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 * 9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) = N3.frac (-6890830262167708939404102034262143592199966535796228936466784272377026231563613883337469420626095879020604426807205912561954012566076879723403560289304113398579) (99049010083840637840712295802048905343247216857916481335827029213122902080331669306881269583157891150512891434264768958379714917118473816104505419961021780459520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (99049010083840637840712295802048905343247216857916481335827029213122902080331669306881269583157891150512891434264768958379714917118473816104505419961021780459520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6890830262167708939404102034262143592199966535796228936466784272377026231563613883337469420626095879020604426807205912561954012566076879723403560289304113398579 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 99049010083840637840712295802048905343247216857916481335827029213122902080331669306881269583157891150512891434264768958379714917118473816104505419961021780459520) * (1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 : Int) = (6416070558970850801434888428411473605620713385176156173819343955985252827112131949454319217899914073366544851129959669756580441645940278991141332253292768416615244015930382809 : Int) * 99049010083840637840712295802048905343247216857916481335827029213122902080331669306881269583157891150512891434264768958379714917118473816104505419961021780459520 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) + ((q11EdgeS005G012082F04LogK : Rat) * L2.lo)) = N3.frac (6416070558970850801434888428411473605620713385176156173819343955985252827112131949454319217899914073366544851129959669756580441645940278991141332253292768416615244015930382809) (1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (14149858583405805405816042257435557906178173836845211619403861316160414582904524186697324226165413021501841633466395565482816416731210545157786488565860254351360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-106935960325249478161126449225250032857283107464303945052007708851431193283565330623473718163486713563689151298051984252438330606490434264 : Int) * 9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320 + (1958054456408219476141822396589266417604824018349050345678545894785611973962593837398682754527419724740974132874161045427230300491332143577721 : Int) * 1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735) * (14149858583405805405816042257435557906178173836845211619403861316160414582904524186697324226165413021501841633466395565482816416731210545157786488565860254351360 : Int) = (-984404323166815556618129141897330731011410544404623964165807981242559803805086314007715141921290208035654832457710281180074727047790554332048135639999564955531 : Int) * 1537100844107692580026398429279519216192162092351832987853445747018230614911373934179777160176898331454510496654833632113383510932016719735 * 9004455462167330712792026891095355031204292441628771030529729928465718370939242664261933598468899195501171948569524450761792265192588528736773219996456525496320 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) = N3.frac (-984404323166815556618129141897330731011410544404623964165807981242559803805086314007715141921290208035654832457710281180074727047790554332048135639999564955531) (14149858583405805405816042257435557906178173836845211619403861316160414582904524186697324226165413021501841633466395565482816416731210545157786488565860254351360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14149858583405805405816042257435557906178173836845211619403861316160414582904524186697324226165413021501841633466395565482816416731210545157786488565860254351360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1025618864935 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (19809802016768127568142459160409781068649443371583296267165405842624580416066333861376253916631578230102578286852953791675942983423694763220901083992204356091904 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-984404323166815556618129141897330731011410544404623964165807981242559803805086314007715141921290208035654832457710281180074727047790554332048135639999564955531 : Int) * 1025618864935 + (1 : Int) * 14149858583405805405816042257435557906178173836845211619403861316160414582904524186697324226165413021501841633466395565482816416731210545157786488565860254351360) * (19809802016768127568142459160409781068649443371583296267165405842624580416066333861376253916631578230102578286852953791675942983423694763220901083992204356091904 : Int) = (-1378166052414226804966401225091597623621370718825969369276992820270189030819297764847960488148702018463550500657612596876399082670752985766583737388681929985065 : Int) * 14149858583405805405816042257435557906178173836845211619403861316160414582904524186697324226165413021501841633466395565482816416731210545157786488565860254351360 * 1025618864935 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) + ((q11EdgeS005G012082F04LogUp - q11EdgeS005G012082F04LogDown) / q11EdgeS005G012082F04LogDown)) = N3.frac (-1378166052414226804966401225091597623621370718825969369276992820270189030819297764847960488148702018463550500657612596876399082670752985766583737388681929985065) (19809802016768127568142459160409781068649443371583296267165405842624580416066333861376253916631578230102578286852953791675942983423694763220901083992204356091904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19809802016768127568142459160409781068649443371583296267165405842624580416066333861376253916631578230102578286852953791675942983423694763220901083992204356091904 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1378166052414226804966401225091597623621370718825969369276992820270189030819297764847960488148702018463550500657612596876399082670752985766583737388681929985065 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 19809802016768127568142459160409781068649443371583296267165405842624580416066333861376253916631578230102578286852953791675942983423694763220901083992204356091904) * (1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 : Int) = (6416070558972692821757065189260918160203245779979711216406587155435090768933158946165349824938111478861945437667033422807051233584409894845068628852327780329033161784405059111 : Int) * 19809802016768127568142459160409781068649443371583296267165405842624580416066333861376253916631578230102578286852953791675942983423694763220901083992204356091904 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) + ((q11EdgeS005G012082F04LogUp - q11EdgeS005G012082F04LogDown) / q11EdgeS005G012082F04LogDown)) + ((q11EdgeS005G012082F04LogK : Rat) * L2.hi)) = N3.frac (6416070558972692821757065189260918160203245779979711216406587155435090768933158946165349824938111478861945437667033422807051233584409894845068628852327780329033161784405059111) (1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3734124003991 : Int) * 1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 ≤ (6416070558970850801434888428411473605620713385176156173819343955985252827112131949454319217899914073366544851129959669756580441645940278991141332253292768416615244015930382809 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (6416070558970850801434888428411473605620713385176156173819343955985252827112131949454319217899914073366544851129959669756580441645940278991141332253292768416615244015930382809 : Int) * 1099511627776 < ((3734124003991 : Int)+1) * 1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) + ((q11EdgeS005G012082F04LogK : Rat) * L2.lo))) = N3.frac (3734124003991) 1099511627776 := root129_rdn_cert (3734124003991 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3734124003993 : Int)-1) * 1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 < (6416070558972692821757065189260918160203245779979711216406587155435090768933158946165349824938111478861945437667033422807051233584409894845068628852327780329033161784405059111 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (6416070558972692821757065189260918160203245779979711216406587155435090768933158946165349824938111478861945437667033422807051233584409894845068628852327780329033161784405059111 : Int) * 1099511627776 ≤ (3734124003993 : Int) * 1889209939648449665846105495491960627427048051031427027432003578436334649664529214990258590377004454622514561353011492889017389623994327852335079573841510400000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) + ((q11EdgeS005G012082F04LogUp - q11EdgeS005G012082F04LogDown) / q11EdgeS005G012082F04LogDown)) + ((q11EdgeS005G012082F04LogK : Rat) * L2.hi))) = N3.frac (3734124003993) 1099511627776 := root129_rup_cert (3734124003993 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082F04LogPositive.lo = N3.frac (3734124003991) (1099511627776) := by simp only [q11EdgeS005G012082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082F04LogPositive.hi = N3.frac (3734124003993) (1099511627776) := by simp only [q11EdgeS005G012082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3734124003991 : Int) * 1099511627776 = (3734124003991 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) + ((q11EdgeS005G012082F04LogK : Rat) * L2.lo))) = q11EdgeS005G012082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3734124003993 : Int) * 1099511627776 = (3734124003993 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082F04LogY * q11EdgeS005G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082F04LogY) * q11EdgeS005G012082F04LogP6) / ((1 : Rat) - (q11EdgeS005G012082F04LogY ^ 2))))) + ((q11EdgeS005G012082F04LogUp - q11EdgeS005G012082F04LogDown) / q11EdgeS005G012082F04LogDown)) + ((q11EdgeS005G012082F04LogK : Rat) * L2.hi))) = q11EdgeS005G012082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082F04LogValue : QI := ⟨((3734124003991 : Rat) / 1099511627776), ((3734124003993 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G012082F04LogValue_exact : logI q11EdgeS005G012082F04LogArgument = q11EdgeS005G012082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082F04LogArgument q11EdgeS005G012082F04LogK q11EdgeS005G012082F04LogPositive q11EdgeS005G012082F04LogValue q11EdgeS005G012082F04LogK_exact q11EdgeS005G012082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F04LogArgument = N3.frac (19120829135213935957879380169721809755067721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (19120829135213935957879380169721809755067721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F04LogPositive.lo = N3.frac (3734124003991) (1099511627776) := by simp only [q11EdgeS005G012082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082F04LogPositive.hi = N3.frac (3734124003993) (1099511627776) := by simp only [q11EdgeS005G012082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082F04LogValue.lo = N3.frac (3734124003991) (1099511627776) := by simp only [q11EdgeS005G012082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082F04LogValue.hi = N3.frac (3734124003993) (1099511627776) := by simp only [q11EdgeS005G012082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3734124003991 : Int) * 1099511627776 = (3734124003991 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082F04LogPositive.lo = q11EdgeS005G012082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3734124003993 : Int) * 1099511627776 = (3734124003993 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082F04LogPositive.hi = q11EdgeS005G012082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082F04AtanMagnitude : Rat := ((4280342695459396812061 : Rat) / 894145147412500000000)
def q11EdgeS005G012082F04AtanReduced : Rat := ((894145147412500000000 : Rat) / 4280342695459396812061)
def q11EdgeS005G012082F04AtanRatio : Rat := ((-703762105809396812061 : Rat) / 18015515929250087248244)
def q11EdgeS005G012082F04AtanDown : Rat := ((-21475782919 : Rat) / 549755813888)
def q11EdgeS005G012082F04AtanUp : Rat := ((-42951565837 : Rat) / 1099511627776)
def q11EdgeS005G012082F04AtanIndex : Nat := 1
theorem q11EdgeS005G012082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082F04AtanArgument = q11EdgeS005G012082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082F04AtanArgument = N3.frac (4280342695459396812061) (894145147412500000000) := by simp only [q11EdgeS005G012082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (4280342695459396812061 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082F04AtanMagnitude = N3.frac (4280342695459396812061) (894145147412500000000) := by simp only [q11EdgeS005G012082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4280342695459396812061 : Int) * 894145147412500000000 = (4280342695459396812061 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082F04AtanArgument = q11EdgeS005G012082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082F04AtanMagnitude = q11EdgeS005G012082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G012082F04AtanMagnitude = N3.frac (4280342695459396812061) (894145147412500000000) := by simp only [q11EdgeS005G012082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 894145147412500000000 < (4280342695459396812061 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 894145147412500000000 * (4280342695459396812061 : Int) = (894145147412500000000 : Int) * 1 * (4280342695459396812061 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G012082F04AtanMagnitude) = N3.frac (894145147412500000000) (4280342695459396812061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G012082F04AtanReduced = N3.frac (894145147412500000000) (4280342695459396812061) := by simp only [q11EdgeS005G012082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (894145147412500000000 : Int) * 4280342695459396812061 = (894145147412500000000 : Int) * 4280342695459396812061 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G012082F04AtanMagnitude) = q11EdgeS005G012082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G012082F04AtanIndex_exact : atIdx q11EdgeS005G012082F04AtanReduced = q11EdgeS005G012082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G012082F04AtanReduced = N3.frac (894145147412500000000) (4280342695459396812061) := by simp only [q11EdgeS005G012082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4280342695459396812061 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4280342695459396812061 ≤ (894145147412500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4280342695459396812061 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (894145147412500000000 : Int) * 8 < (3 : Int) * 4280342695459396812061 := by decide +kernel
  have hBridge25 : q11EdgeS005G012082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G012082F04AtanIndex]
theorem q11EdgeS005G012082F04AtanRatio_exact : (q11EdgeS005G012082F04AtanReduced - (q11EdgeS005G012082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082F04AtanReduced * ((q11EdgeS005G012082F04AtanIndex : Rat) / 4)) = q11EdgeS005G012082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G012082F04AtanReduced = N3.frac (894145147412500000000) (4280342695459396812061) := by simp only [q11EdgeS005G012082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G012082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G012082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17121370781837587248244 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((894145147412500000000 : Int) * 4 - (1 : Int) * 4280342695459396812061) * (17121370781837587248244 : Int) = (-703762105809396812061 : Int) * 4280342695459396812061 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082F04AtanReduced - ((q11EdgeS005G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-703762105809396812061) (17121370781837587248244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (894145147412500000000 : Int) * (1 : Int) * (4280342695459396812061 : Int) = (223536286853125000000 : Int) * 4280342695459396812061 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082F04AtanReduced * ((q11EdgeS005G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (223536286853125000000) (4280342695459396812061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4280342695459396812061 + (223536286853125000000 : Int) * 1) * (4280342695459396812061 : Int) = (4503878982312521812061 : Int) * 1 * 4280342695459396812061 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082F04AtanReduced * ((q11EdgeS005G012082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4503878982312521812061) (4280342695459396812061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17121370781837587248244 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4280342695459396812061 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18015515929250087248244 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4503878982312521812061 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-703762105809396812061 : Int) * 4280342695459396812061 * (18015515929250087248244 : Int) = (-703762105809396812061 : Int) * 17121370781837587248244 * (4503878982312521812061 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082F04AtanReduced - ((q11EdgeS005G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F04AtanReduced * ((q11EdgeS005G012082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-703762105809396812061) (18015515929250087248244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082F04AtanRatio = N3.frac (-703762105809396812061) (18015515929250087248244) := by simp only [q11EdgeS005G012082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (18015515929250087248244 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (18015515929250087248244 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-703762105809396812061 : Int) * 18015515929250087248244 = (-703762105809396812061 : Int) * 18015515929250087248244 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082F04AtanReduced - ((q11EdgeS005G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082F04AtanReduced * ((q11EdgeS005G012082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082F04AtanDown_exact : rdn q11EdgeS005G012082F04AtanRatio = q11EdgeS005G012082F04AtanDown := by
  have hBridge1 : q11EdgeS005G012082F04AtanRatio = N3.frac (-703762105809396812061) (18015515929250087248244) := by simp only [q11EdgeS005G012082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18015515929250087248244 : Nat) := by decide +kernel
  have hInt3 : (-42951565838 : Int) * 18015515929250087248244 ≤ (-703762105809396812061 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-703762105809396812061 : Int) * 1099511627776 < ((-42951565838 : Int)+1) * 18015515929250087248244 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082F04AtanRatio) = N3.frac (-42951565838) 1099511627776 := root129_rdn_cert (-42951565838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-42951565838 : Int) * 549755813888 = (-21475782919 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082F04AtanRatio) = q11EdgeS005G012082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082F04AtanUp_exact : rup q11EdgeS005G012082F04AtanRatio = q11EdgeS005G012082F04AtanUp := by
  have hBridge1 : q11EdgeS005G012082F04AtanRatio = N3.frac (-703762105809396812061) (18015515929250087248244) := by simp only [q11EdgeS005G012082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18015515929250087248244 : Nat) := by decide +kernel
  have hInt3 : ((-42951565837 : Int)-1) * 18015515929250087248244 < (-703762105809396812061 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-703762105809396812061 : Int) * 1099511627776 ≤ (-42951565837 : Int) * 18015515929250087248244 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082F04AtanRatio) = N3.frac (-42951565837) 1099511627776 := root129_rup_cert (-42951565837 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082F04AtanUp = N3.frac (-42951565837) (1099511627776) := by simp only [q11EdgeS005G012082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-42951565837 : Int) * 1099511627776 = (-42951565837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082F04AtanRatio) = q11EdgeS005G012082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082F04AtanH0 : Rat := ((8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G012082F04AtanH1 : Rat := ((9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G012082F04AtanH2 : Rat := ((19110811921853981441370967904934653830345626715630820720688880815145645717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G012082F04AtanH3 : Rat := ((9032321602335685120155879267862688908408820445919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G012082F04AtanH4 : Rat := ((3320395120672374120996935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G012082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082F04AtanP1 : Rat := ((461209251984012160561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G012082F04AtanP2 : Rat := ((212713974115652025062741031753927243834721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G012082F04AtanP3 : Rat := ((98105652888426395106879397731438724674514294706574677998638481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G012082F04AtanP4 : Rat := ((45247234784074279717861879295588988035699418152363804642813867270920854105165147841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G012082F04AtanP5 : Rat := ((20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G012082F04AtanP6 : Rat := ((9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G012082F04AtanH6_exact : hsum (-q11EdgeS005G012082F04AtanDown ^ 2) 6 0 = q11EdgeS005G012082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge8 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (-461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082F04AtanH5_exact : hsum (-q11EdgeS005G012082F04AtanDown ^ 2) 5 1 = q11EdgeS005G012082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge8 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (-461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-461209251984012160561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH6)) = q11EdgeS005G012082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F04AtanDown ^ 2) 5 0 q11EdgeS005G012082F04AtanH6 q11EdgeS005G012082F04AtanH5 q11EdgeS005G012082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_54d88f8274cc8d59 : q11EdgeS005G012082F04AtanH4 = N3.frac (3320395120672374120996935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanH4_exact : hsum (-q11EdgeS005G012082F04AtanDown ^ 2) 4 2 = q11EdgeS005G012082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge8 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (-461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F04AtanH4 = N3.frac (3320395120672374120996935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_54d88f8274cc8d59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-461209251984012160561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-461209251984012160561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH5) = N3.frac (-461209251984012160561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-461209251984012160561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320395120672374120996935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH5)) = N3.frac (3320395120672374120996935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320395120672374120996935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320395120672374120996935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH5)) = q11EdgeS005G012082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F04AtanDown ^ 2) 4 1 q11EdgeS005G012082F04AtanH5 q11EdgeS005G012082F04AtanH4 q11EdgeS005G012082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5bcd501184cf7a6f : q11EdgeS005G012082F04AtanH3 = N3.frac (9032321602335685120155879267862688908408820445919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanH3_exact : hsum (-q11EdgeS005G012082F04AtanDown ^ 2) 3 3 = q11EdgeS005G012082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge8 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (-461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F04AtanH3 = N3.frac (9032321602335685120155879267862688908408820445919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5bcd501184cf7a6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F04AtanH4 = N3.frac (3320395120672374120996935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_54d88f8274cc8d59
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-461209251984012160561 : Int) * (3320395120672374120996935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1531396949896669461345804938473182244608880535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH4) = N3.frac (-1531396949896669461345804938473182244608880535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1531396949896669461345804938473182244608880535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9032321602335685120155879267862688908408820445919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH4)) = N3.frac (9032321602335685120155879267862688908408820445919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9032321602335685120155879267862688908408820445919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9032321602335685120155879267862688908408820445919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH4)) = q11EdgeS005G012082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F04AtanDown ^ 2) 3 2 q11EdgeS005G012082F04AtanH4 q11EdgeS005G012082F04AtanH3 q11EdgeS005G012082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5e6659070f86ad0 : q11EdgeS005G012082F04AtanH2 = N3.frac (19110811921853981441370967904934653830345626715630820720688880815145645717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanH2_exact : hsum (-q11EdgeS005G012082F04AtanDown ^ 2) 2 4 = q11EdgeS005G012082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge8 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (-461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F04AtanH2 = N3.frac (19110811921853981441370967904934653830345626715630820720688880815145645717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f5e6659070f86ad0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F04AtanH3 = N3.frac (9032321602335685120155879267862688908408820445919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5bcd501184cf7a6f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-461209251984012160561 : Int) * (9032321602335685120155879267862688908408820445919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-4165790289892275479635069059452144769769471045098162044327266645200559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH3) = N3.frac (-4165790289892275479635069059452144769769471045098162044327266645200559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-4165790289892275479635069059452144769769471045098162044327266645200559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19110811921853981441370967904934653830345626715630820720688880815145645717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH3)) = N3.frac (19110811921853981441370967904934653830345626715630820720688880815145645717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19110811921853981441370967904934653830345626715630820720688880815145645717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19110811921853981441370967904934653830345626715630820720688880815145645717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH3)) = q11EdgeS005G012082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F04AtanDown ^ 2) 2 3 q11EdgeS005G012082F04AtanH3 q11EdgeS005G012082F04AtanH2 q11EdgeS005G012082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_460cfef85cf2a44e : q11EdgeS005G012082F04AtanH1 = N3.frac (9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanH1_exact : hsum (-q11EdgeS005G012082F04AtanDown ^ 2) 1 5 = q11EdgeS005G012082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge8 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (-461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F04AtanH1 = N3.frac (9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_460cfef85cf2a44e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F04AtanH2 = N3.frac (19110811921853981441370967904934653830345626715630820720688880815145645717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f5e6659070f86ad0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-461209251984012160561 : Int) * (19110811921853981441370967904934653830345626715630820720688880815145645717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8814083271285416641241057491463393975072523937760695306929685172188305440249417660876625967237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH2) = N3.frac (-8814083271285416641241057491463393975072523937760695306929685172188305440249417660876625967237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8814083271285416641241057491463393975072523937760695306929685172188305440249417660876625967237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH2)) = N3.frac (9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH2)) = q11EdgeS005G012082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F04AtanDown ^ 2) 1 4 q11EdgeS005G012082F04AtanH2 q11EdgeS005G012082F04AtanH1 q11EdgeS005G012082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_957e9b21d913e757 : q11EdgeS005G012082F04AtanH0 = N3.frac (8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanH0_exact : hsum (-q11EdgeS005G012082F04AtanDown ^ 2) 0 6 = q11EdgeS005G012082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge8 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (-461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082F04AtanH0 = N3.frac (8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_957e9b21d913e757
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082F04AtanH1 = N3.frac (9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_460cfef85cf2a44e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-461209251984012160561 : Int) * (9628158676450008119164423280890695560580098270288543794102574443869467097984124938888034352203643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4440595861148884805021453046071536414998953771794688398603075508150121070594739213102032565236289159283687779885123723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH1) = N3.frac (-4440595861148884805021453046071536414998953771794688398603075508150121070594739213102032565236289159283687779885123723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4440595861148884805021453046071536414998953771794688398603075508150121070594739213102032565236289159283687779885123723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH1)) = N3.frac (8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082F04AtanDown ^ 2)) * q11EdgeS005G012082F04AtanH1)) = q11EdgeS005G012082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082F04AtanDown ^ 2) 0 5 q11EdgeS005G012082F04AtanH1 q11EdgeS005G012082F04AtanH0 q11EdgeS005G012082F04AtanH1_exact hBridge33
theorem q11EdgeS005G012082F04AtanP0_exact : (q11EdgeS005G012082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G012082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9219ca2107a33314 : q11EdgeS005G012082F04AtanP1 = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanP1_exact : (q11EdgeS005G012082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G012082F04AtanP1 = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9219ca2107a33314
  have hBridge2 : q11EdgeS005G012082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge10 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (461209251984012160561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F04AtanP0 * (q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (461209251984012160561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (461209251984012160561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F04AtanP0 * (q11EdgeS005G012082F04AtanDown ^ 2)) = q11EdgeS005G012082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04AtanDown ^ 2) 0 q11EdgeS005G012082F04AtanP0 q11EdgeS005G012082F04AtanP1 q11EdgeS005G012082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_864a89552d40645c : q11EdgeS005G012082F04AtanP2 = N3.frac (212713974115652025062741031753927243834721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanP2_exact : (q11EdgeS005G012082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G012082F04AtanP2 = N3.frac (212713974115652025062741031753927243834721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_864a89552d40645c
  have hBridge2 : q11EdgeS005G012082F04AtanP1 = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9219ca2107a33314
  have hBridge3 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge10 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (461209251984012160561 : Int) * (461209251984012160561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (212713974115652025062741031753927243834721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F04AtanP1 * (q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (212713974115652025062741031753927243834721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212713974115652025062741031753927243834721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (212713974115652025062741031753927243834721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F04AtanP1 * (q11EdgeS005G012082F04AtanDown ^ 2)) = q11EdgeS005G012082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04AtanDown ^ 2) 1 q11EdgeS005G012082F04AtanP1 q11EdgeS005G012082F04AtanP2 q11EdgeS005G012082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d4dbea6f2102e0c : q11EdgeS005G012082F04AtanP3 = N3.frac (98105652888426395106879397731438724674514294706574677998638481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanP3_exact : (q11EdgeS005G012082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G012082F04AtanP3 = N3.frac (98105652888426395106879397731438724674514294706574677998638481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d4dbea6f2102e0c
  have hBridge2 : q11EdgeS005G012082F04AtanP2 = N3.frac (212713974115652025062741031753927243834721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_864a89552d40645c
  have hBridge3 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge10 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212713974115652025062741031753927243834721 : Int) * (461209251984012160561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (98105652888426395106879397731438724674514294706574677998638481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F04AtanP2 * (q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (98105652888426395106879397731438724674514294706574677998638481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98105652888426395106879397731438724674514294706574677998638481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (98105652888426395106879397731438724674514294706574677998638481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F04AtanP2 * (q11EdgeS005G012082F04AtanDown ^ 2)) = q11EdgeS005G012082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04AtanDown ^ 2) 2 q11EdgeS005G012082F04AtanP2 q11EdgeS005G012082F04AtanP3 q11EdgeS005G012082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9004f91277468e21 : q11EdgeS005G012082F04AtanP4 = N3.frac (45247234784074279717861879295588988035699418152363804642813867270920854105165147841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanP4_exact : (q11EdgeS005G012082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G012082F04AtanP4 = N3.frac (45247234784074279717861879295588988035699418152363804642813867270920854105165147841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9004f91277468e21
  have hBridge2 : q11EdgeS005G012082F04AtanP3 = N3.frac (98105652888426395106879397731438724674514294706574677998638481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8d4dbea6f2102e0c
  have hBridge3 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge10 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98105652888426395106879397731438724674514294706574677998638481 : Int) * (461209251984012160561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (45247234784074279717861879295588988035699418152363804642813867270920854105165147841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F04AtanP3 * (q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (45247234784074279717861879295588988035699418152363804642813867270920854105165147841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45247234784074279717861879295588988035699418152363804642813867270920854105165147841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (45247234784074279717861879295588988035699418152363804642813867270920854105165147841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F04AtanP3 * (q11EdgeS005G012082F04AtanDown ^ 2)) = q11EdgeS005G012082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04AtanDown ^ 2) 3 q11EdgeS005G012082F04AtanP3 q11EdgeS005G012082F04AtanP4 q11EdgeS005G012082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b10bb3c86fd58fce : q11EdgeS005G012082F04AtanP5 = N3.frac (20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanP5_exact : (q11EdgeS005G012082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G012082F04AtanP5 = N3.frac (20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b10bb3c86fd58fce
  have hBridge2 : q11EdgeS005G012082F04AtanP4 = N3.frac (45247234784074279717861879295588988035699418152363804642813867270920854105165147841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9004f91277468e21
  have hBridge3 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge10 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45247234784074279717861879295588988035699418152363804642813867270920854105165147841 : Int) * (461209251984012160561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F04AtanP4 * (q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F04AtanP4 * (q11EdgeS005G012082F04AtanDown ^ 2)) = q11EdgeS005G012082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04AtanDown ^ 2) 4 q11EdgeS005G012082F04AtanP4 q11EdgeS005G012082F04AtanP5 q11EdgeS005G012082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2883ac02546ef70d : q11EdgeS005G012082F04AtanP6 = N3.frac (9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanP6_exact : (q11EdgeS005G012082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G012082F04AtanP6 = N3.frac (9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2883ac02546ef70d
  have hBridge2 : q11EdgeS005G012082F04AtanP5 = N3.frac (20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b10bb3c86fd58fce
  have hBridge3 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21475782919 : Int) * (-21475782919 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (461209251984012160561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082F04AtanDown ^ 2) = (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanDown) := pow_two q11EdgeS005G012082F04AtanDown
  have hBridge10 : (q11EdgeS005G012082F04AtanDown ^ 2) = N3.frac (461209251984012160561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20868443309107874536327332970854134124825202781235678073700596352304217617954207443106900527739394498801 : Int) * (461209251984012160561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082F04AtanP5 * (q11EdgeS005G012082F04AtanDown ^ 2)) = N3.frac (9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082F04AtanP5 * (q11EdgeS005G012082F04AtanDown ^ 2)) = q11EdgeS005G012082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082F04AtanDown ^ 2) 5 q11EdgeS005G012082F04AtanP5 q11EdgeS005G012082F04AtanP6 q11EdgeS005G012082F04AtanP5_exact hBridge19
def q11EdgeS005G012082F04AtanSeries : QI := ⟨((-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351 : Rat) / (45045 * 2 ^ 507)), ((-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G012082F04AtanShifted : QI := ⟨((370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G012082F04AtanPositive : QI := ⟨((2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G012082F04AtanValue : QI := ⟨((1500681675111 : Rat) / 1099511627776), ((1500681675113 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1ddb6b890940b731 : q11EdgeS005G012082F04AtanSeries.lo = N3.frac (-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_304cc2b01dfb0020 : q11EdgeS005G012082F04AtanSeries.hi = N3.frac (-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanSeries_exact : atser q11EdgeS005G012082F04AtanRatio = q11EdgeS005G012082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082F04AtanRatio q11EdgeS005G012082F04AtanDown q11EdgeS005G012082F04AtanUp q11EdgeS005G012082F04AtanH0 q11EdgeS005G012082F04AtanP6 q11EdgeS005G012082F04AtanSeries
    q11EdgeS005G012082F04AtanDown_exact q11EdgeS005G012082F04AtanUp_exact q11EdgeS005G012082F04AtanH0_exact q11EdgeS005G012082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F04AtanDown = N3.frac (-21475782919) (549755813888) := by simp only [q11EdgeS005G012082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082F04AtanUp = N3.frac (-42951565837) (1099511627776) := by simp only [q11EdgeS005G012082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082F04AtanH0 = N3.frac (8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_957e9b21d913e757
  have hBridge7 : q11EdgeS005G012082F04AtanP6 = N3.frac (9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2883ac02546ef70d
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-21475782919 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-21475782919 : Int) * (8733348298251290825309978479561776260999484026846622764685610469817381138976626685974125652118042603345994135350554392437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-187555492209262789075893448711630385231272404931566038602671789732791678913747004522882704555716395512652193099035610098278947383603 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanH0) = N3.frac (-187555492209262789075893448711630385231272404931566038602671789732791678913747004522882704555716395512652193099035610098278947383603) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G012082F04AtanDown) = N3.frac (21475782919) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21475782919) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21475782919 : Int) * (9624719128664406281241485522225215028533199642404950594077240652539538740982692876129799236182199534774482301970089733987361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (206698378663543619697962204892390067780875386504777146049322907372461040065734880943811325263300927540759573537717053158063021125686759 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G012082F04AtanDown) * q11EdgeS005G012082F04AtanP6) = N3.frac (206698378663543619697962204892390067780875386504777146049322907372461040065734880943811325263300927540759573537717053158063021125686759) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (206698378663543619697962204892390067780875386504777146049322907372461040065734880943811325263300927540759573537717053158063021125686759 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (206698378663543619697962204892390067780875386504777146049322907372461040065734880943811325263300927540759573537717053158063021125686759 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G012082F04AtanDown) * q11EdgeS005G012082F04AtanP6) / (13 : Rat)) = N3.frac (206698378663543619697962204892390067780875386504777146049322907372461040065734880943811325263300927540759573537717053158063021125686759) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-187555492209262789075893448711630385231272404931566038602671789732791678913747004522882704555716395512652193099035610098278947383603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (206698378663543619697962204892390067780875386504777146049322907372461040065734880943811325263300927540759573537717053158063021125686759 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanH0) - (((-q11EdgeS005G012082F04AtanDown) * q11EdgeS005G012082F04AtanP6) / (13 : Rat))) = N3.frac (-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-187555492209262789075893448711630385231272404931566038602671789732791678913747004522882704555716395512652193099035610098278947383603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (206698378663543619697962204892390067780875386504777146049322907372461040065734880943811325263300927540759573537717053158063021125686759 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-736907200712501694972252909023576859546637183508340962125581958619146875974207964671009863842851242668722905781698040739701510421282356189737604489322384481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanH0) + (((-q11EdgeS005G012082F04AtanDown) * q11EdgeS005G012082F04AtanP6) / (13 : Rat))) = N3.frac (-736907200712501694972252909023576859546637183508340962125581958619146875974207964671009863842851242668722905781698040739701510421282356189737604489322384481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-42951565837 : Int) * 549755813888 - (-21475782919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G012082F04AtanUp - q11EdgeS005G012082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-736907200712501694972252909023576859546637183508340962125581958619146875974207964671009863842851242668722905781698040739701510421282356189737604489322384481 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanH0) + (((-q11EdgeS005G012082F04AtanDown) * q11EdgeS005G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F04AtanUp - q11EdgeS005G012082F04AtanDown)) = N3.frac (-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G012082F04AtanSeries.lo = N3.frac (-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ddb6b890940b731
  have hBridge53 : q11EdgeS005G012082F04AtanSeries.hi = N3.frac (-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_304cc2b01dfb0020
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanH0) - (((-q11EdgeS005G012082F04AtanDown) * q11EdgeS005G012082F04AtanP6) / (13 : Rat))) = q11EdgeS005G012082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G012082F04AtanDown * q11EdgeS005G012082F04AtanH0) + (((-q11EdgeS005G012082F04AtanDown) * q11EdgeS005G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G012082F04AtanUp - q11EdgeS005G012082F04AtanDown)) = q11EdgeS005G012082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e66e93f723a4a5bb : q11EdgeS005G012082F04AtanShifted.lo = N3.frac (370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03b88574ea9b27df : q11EdgeS005G012082F04AtanShifted.hi = N3.frac (370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanShifted_exact : atanS q11EdgeS005G012082F04AtanReduced = q11EdgeS005G012082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082F04AtanReduced q11EdgeS005G012082F04AtanRatio q11EdgeS005G012082F04AtanIndex q11EdgeS005G012082F04AtanSeries q11EdgeS005G012082F04AtanShifted
    q11EdgeS005G012082F04AtanIndex_exact q11EdgeS005G012082F04AtanRatio_exact q11EdgeS005G012082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082F04AtanSeries.lo = N3.frac (-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ddb6b890940b731
  have hBridge9 : q11EdgeS005G012082F04AtanSeries.hi = N3.frac (-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_304cc2b01dfb0020
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-736907200712501696404672673161934144053515263412604131847048387097252498096015712762164871498393967609335389856373468597165355037661534575114340890331624351 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G012082F04AtanSeries.lo) = N3.frac (370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-736907200695336269746546870197577830345461258674058051562063449648144590177537448316623103301064232364463262734713860550203980962258252910382924214466202721 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G012082F04AtanSeries.hi) = N3.frac (370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082F04AtanShifted.lo = N3.frac (370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e66e93f723a4a5bb
  have hBridge21 : q11EdgeS005G012082F04AtanShifted.hi = N3.frac (370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03b88574ea9b27df
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G012082F04AtanSeries.lo) = q11EdgeS005G012082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G012082F04AtanSeries.hi) = q11EdgeS005G012082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2b7eed00ae1765e1 : q11EdgeS005G012082F04AtanPositive.lo = N3.frac (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_671a1884187d2199 : q11EdgeS005G012082F04AtanPositive.hi = N3.frac (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082F04AtanPositive_exact : atanP q11EdgeS005G012082F04AtanMagnitude = q11EdgeS005G012082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082F04AtanMagnitude q11EdgeS005G012082F04AtanReduced q11EdgeS005G012082F04AtanShifted q11EdgeS005G012082F04AtanPositive
    q11EdgeS005G012082F04AtanReduced_exact q11EdgeS005G012082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F04AtanMagnitude = N3.frac (4280342695459396812061) (894145147412500000000) := by simp only [q11EdgeS005G012082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 894145147412500000000 < (4280342695459396812061 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G012082F04AtanShifted.lo = N3.frac (370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e66e93f723a4a5bb
  have hBridge24 : q11EdgeS005G012082F04AtanShifted.hi = N3.frac (370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_03b88574ea9b27df
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (370666344710604066707486033100140474688953545907072569872471193040673868464115286926127480223469130264314657771716570618340567804248346944206353950780328491118097896786799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F04AtanShifted.hi) = N3.frac (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (370666344708967044050485207959461798884343436387943057423134741554477881678255165340036467555503606738313714220012391011594851052085993125811156496893397075779360506033297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F04AtanShifted.lo) = N3.frac (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G012082F04AtanPositive.lo = N3.frac (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b7eed00ae1765e1
  have hBridge46 : q11EdgeS005G012082F04AtanPositive.hi = N3.frac (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_671a1884187d2199
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G012082F04AtanShifted.hi) = q11EdgeS005G012082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G012082F04AtanShifted.lo) = q11EdgeS005G012082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G012082F04AtanValue_exact : atanI q11EdgeS005G012082F04AtanArgument = q11EdgeS005G012082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082F04AtanArgument q11EdgeS005G012082F04AtanMagnitude q11EdgeS005G012082F04AtanPositive q11EdgeS005G012082F04AtanValue
    q11EdgeS005G012082F04AtanMagnitude_exact q11EdgeS005G012082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F04AtanArgument = N3.frac (4280342695459396812061) (894145147412500000000) := by simp only [q11EdgeS005G012082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (4280342695459396812061 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082F04AtanPositive.lo = N3.frac (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b7eed00ae1765e1
  have hBridge10 : q11EdgeS005G012082F04AtanPositive.hi = N3.frac (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_671a1884187d2199
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1500681675111 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1218316209024831066953739107453282640018036770587978450369239331498033811631540981028171139720168646501549510886598528753410527556468412976580878887466151962030907857043456 rfl
  have hInt13 : (2456649692699124562439604863856084922885440108137352058775939735508229592740071926527071488001614774946461321964349480945408115723550981108418618214577941057647151093953681 : Int) * 1099511627776 < ((1500681675111 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 581609083122162469847336696911942015885266952117219955908529951654924524050204201158314471959767300261898861751657616249155284468792909412178685629909848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G012082F04AtanPositive.lo) = N3.frac (1500681675111) 1099511627776 := root129_rdn_cert (1500681675111 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1500681675113 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1218316373078201241974084397950617114346339330714813367809040022742279509926409424557412250133095572419301530210462955128842498231588853554283532160053542237953751030693887 rfl
  have hInt17 : (2456649692700761585105605315457498566374055596678307694504792705607951571557320894528927292347989024383394693574453340285971074338904615651826644728591179084929686307294063 : Int) * 1099511627776 ≤ (1500681675113 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 581608919068792294826991406414607541556964391990385038468729260410678825755335757629073361546840374344146842427793189873723313793672468834476032357322457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G012082F04AtanPositive.hi) = N3.frac (1500681675113) 1099511627776 := root129_rup_cert (1500681675113 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082F04AtanValue.lo = N3.frac (1500681675111) (1099511627776) := by simp only [q11EdgeS005G012082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082F04AtanValue.hi = N3.frac (1500681675113) (1099511627776) := by simp only [q11EdgeS005G012082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1500681675111 : Int) * 1099511627776 = (1500681675111 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082F04AtanPositive.lo) = q11EdgeS005G012082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1500681675113 : Int) * 1099511627776 = (1500681675113 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082F04AtanPositive.hi) = q11EdgeS005G012082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082F04 : EV := ⟨⟨((5781406928049 : Rat) / 1099511627776), ((5781406928057 : Rat) / 1099511627776)⟩, ⟨((3734124003991 : Rat) / 2199023255552), ((3734124003993 : Rat) / 2199023255552)⟩, ⟨((1500681675111 : Rat) / 1099511627776), ((1500681675113 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082F04AtU_exact : edge q11EdgeS005G012082F04U q11EdgeS005G012082Y = q11EdgeS005G012082F04 := by
  refine q11Edge082_exact q11EdgeS005G012082F04U q11EdgeS005G012082Y q11EdgeS005G012082F04LogArgument q11EdgeS005G012082F04AtanArgument q11EdgeS005G012082F04LogValue q11EdgeS005G012082F04AtanValue q11EdgeS005G012082F04
    q11EdgeS005G012082F04LogArgument_exact q11EdgeS005G012082F04AtanArgument_exact q11EdgeS005G012082F04LogValue_exact q11EdgeS005G012082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082F04U = N3.frac (4280342695459396812061) (800359831592118445000) := by simp only [q11EdgeS005G012082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (800359831592118445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (4280342695459396812061 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082F04LogValue.lo = N3.frac (3734124003991) (1099511627776) := by simp only [q11EdgeS005G012082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082F04LogValue.hi = N3.frac (3734124003993) (1099511627776) := by simp only [q11EdgeS005G012082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3734124003991 : Int) * (2199023255552 : Int) = (3734124003991 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.lo) = N3.frac (3734124003991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3734124003993 : Int) * (2199023255552 : Int) = (3734124003993 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.hi) = N3.frac (3734124003993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082F04AtanValue.lo = N3.frac (1500681675111) (1099511627776) := by simp only [q11EdgeS005G012082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082F04AtanValue.hi = N3.frac (1500681675113) (1099511627776) := by simp only [q11EdgeS005G012082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3734124003991 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1535100748439 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.lo) - (1 : Rat)) = N3.frac (1535100748439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4280342695459396812061 : Int) * (1535100748439 : Int) * (1760009882480750762308287856640000 : Int) = (6570757275375126693130331722122779 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.lo) - (1 : Rat))) = N3.frac (6570757275375126693130331722122779) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (1500681675111 : Int) * (5500030882752346132213399552 : Int) = (8386420235071015795626796875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082F04AtanValue.lo) = N3.frac (8386420235071015795626796875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((6570757275375126693130331722122779 : Int) * 5500030882752346132213399552 + (8386420235071015795626796875 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (9254411750597851747730906722122779 : Int) * 1760009882480750762308287856640000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F04AtanValue.lo)) = N3.frac (9254411750597851747730906722122779) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3734124003993 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1535100748441 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.hi) - (1 : Rat)) = N3.frac (1535100748441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (4280342695459396812061 : Int) * (1535100748441 : Int) * (1760009882480750762308287856640000 : Int) = (6570757275383687378521250515746901 : Int) * 800359831592118445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.hi) - (1 : Rat))) = N3.frac (6570757275383687378521250515746901) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (1500681675113 : Int) * (5500030882752346132213399552 : Int) = (8386420235082192609969453125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082F04AtanValue.hi) = N3.frac (8386420235082192609969453125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1760009882480750762308287856640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((6570757275383687378521250515746901 : Int) * 5500030882752346132213399552 + (8386420235082192609969453125 : Int) * 1760009882480750762308287856640000) * (1760009882480750762308287856640000 : Int) = (9254411750609989013711475515746901 : Int) * 1760009882480750762308287856640000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F04AtanValue.hi)) = N3.frac (9254411750609989013711475515746901) (1760009882480750762308287856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt79 : (5781406928049 : Int) * 1760009882480750762308287856640000 ≤ (9254411750597851747730906722122779 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9254411750597851747730906722122779 : Int) * 1099511627776 < ((5781406928049 : Int)+1) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F04AtanValue.lo))) = N3.frac (5781406928049) 1099511627776 := root129_rdn_cert (5781406928049 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1760009882480750762308287856640000 : Nat) := by decide +kernel
  have hInt83 : ((5781406928057 : Int)-1) * 1760009882480750762308287856640000 < (9254411750609989013711475515746901 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (9254411750609989013711475515746901 : Int) * 1099511627776 ≤ (5781406928057 : Int) * 1760009882480750762308287856640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F04AtanValue.hi))) = N3.frac (5781406928057) 1099511627776 := root129_rup_cert (5781406928057 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082F04.g.lo = N3.frac (5781406928049) (1099511627776) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5781406928049 : Int) * 1099511627776 = (5781406928049 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F04AtanValue.lo))) = q11EdgeS005G012082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082F04.g.hi = N3.frac (5781406928057) (1099511627776) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5781406928057 : Int) * 1099511627776 = (5781406928057 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082F04AtanValue.hi))) = q11EdgeS005G012082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082F04.l.lo = N3.frac (3734124003991) (2199023255552) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3734124003991 : Int) * 2199023255552 = (3734124003991 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.lo) = q11EdgeS005G012082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082F04.l.hi = N3.frac (3734124003993) (2199023255552) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3734124003993 : Int) * 2199023255552 = (3734124003993 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082F04LogValue.hi) = q11EdgeS005G012082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082F04.a.lo = N3.frac (1500681675111) (1099511627776) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1500681675111 : Int) * 1099511627776 = (1500681675111 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082F04AtanValue.lo = q11EdgeS005G012082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082F04.a.hi = N3.frac (1500681675113) (1099511627776) := by simp only [q11EdgeS005G012082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1500681675113 : Int) * 1099511627776 = (1500681675113 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082F04AtanValue.hi = q11EdgeS005G012082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082F04_exact : edge (q11EdgeS005G012082X + frequencyEdge 4) q11EdgeS005G012082Y = q11EdgeS005G012082F04 := by
  rw [q11EdgeS005G012082F04U_exact]
  exact q11EdgeS005G012082F04AtU_exact

end Li2Lean.P0.Q11Data
end
