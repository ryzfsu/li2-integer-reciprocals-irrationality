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

def q11EdgeS005G012082P05U : Rat := ((-10795699674119914907 : Rat) / 400179915796059222500)
def q11EdgeS005G012082P05LogArgument : Rat := ((199990433291784131698209892160220920818649 : Rat) / 160143965006541049623742460727304506250000)
def q11EdgeS005G012082P05AtanArgument : Rat := ((-10795699674119914907 : Rat) / 447072573706250000000)
theorem q11EdgeS005G012082P05U_exact : q11EdgeS005G012082X - pinnedEdge 5 = q11EdgeS005G012082P05U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (28 : Int) * 800359831592118445000) * (400179915796059222500 : Int) = (-10795699674119914907 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 5) = N3.frac (-10795699674119914907) (400179915796059222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P05U = N3.frac (-10795699674119914907) (400179915796059222500) := by simp only [q11EdgeS005G012082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-10795699674119914907 : Int) * 400179915796059222500 = (-10795699674119914907 : Int) * 400179915796059222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 5) = q11EdgeS005G012082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P05LogArgument_exact : q11EdgeS005G012082P05U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P05LogArgument := by
  have hBridge1 : q11EdgeS005G012082P05U = N3.frac (-10795699674119914907) (400179915796059222500) := by simp only [q11EdgeS005G012082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10795699674119914907 : Int) * (-10795699674119914907 : Int) * (160143965006541049623742460727304506250000 : Int) = (116547131453792836920829660220920818649 : Int) * 400179915796059222500 * 400179915796059222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P05U * q11EdgeS005G012082P05U) = N3.frac (116547131453792836920829660220920818649) (160143965006541049623742460727304506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05U ^ 2) = (q11EdgeS005G012082P05U * q11EdgeS005G012082P05U) := pow_two q11EdgeS005G012082P05U
  have hBridge8 : (q11EdgeS005G012082P05U ^ 2) = N3.frac (116547131453792836920829660220920818649) (160143965006541049623742460727304506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178829029482500000 : Int) * (178829029482500000 : Int) * (25623034401046567939798793716368721 : Int) = (31979821785652854217806250000000000 : Int) * 160071966318423689 * 160071966318423689 := by decide +kernel
  have hBridge14 : (q11EdgeS005G012082Y * q11EdgeS005G012082Y) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G012082Y ^ 2) = (q11EdgeS005G012082Y * q11EdgeS005G012082Y) := pow_two q11EdgeS005G012082Y
  have hBridge16 : (q11EdgeS005G012082Y ^ 2) = N3.frac (31979821785652854217806250000000000) (25623034401046567939798793716368721) := hBridge15.trans hBridge14
  have hInt17 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25623034401046567939798793716368721 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((116547131453792836920829660220920818649 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 160143965006541049623742460727304506250000) * (160143965006541049623742460727304506250000 : Int) = (199990433291784131698209892160220920818649 : Int) * 160143965006541049623742460727304506250000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P05U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (199990433291784131698209892160220920818649) (160143965006541049623742460727304506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P05LogArgument = N3.frac (199990433291784131698209892160220920818649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (199990433291784131698209892160220920818649 : Int) * 160143965006541049623742460727304506250000 = (199990433291784131698209892160220920818649 : Int) * 160143965006541049623742460727304506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P05U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P05AtanArgument_exact : q11EdgeS005G012082P05U / q11EdgeS005G012082Y = q11EdgeS005G012082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P05U = N3.frac (-10795699674119914907) (400179915796059222500) := by simp only [q11EdgeS005G012082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10795699674119914907 : Int) * 160071966318423689 * (447072573706250000000 : Int) = (-10795699674119914907 : Int) * 400179915796059222500 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P05U / q11EdgeS005G012082Y) = N3.frac (-10795699674119914907) (447072573706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P05AtanArgument = N3.frac (-10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-10795699674119914907 : Int) * 447072573706250000000 = (-10795699674119914907 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P05U / q11EdgeS005G012082Y) = q11EdgeS005G012082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P05LogK : Int := 0
def q11EdgeS005G012082P05LogDown : Rat := ((686544156813 : Rat) / 549755813888)
def q11EdgeS005G012082P05LogUp : Rat := ((1373088313627 : Rat) / 1099511627776)
def q11EdgeS005G012082P05LogY : Rat := ((136788342925 : Rat) / 1236299970701)
theorem q11EdgeS005G012082P05LogK_exact : logRed q11EdgeS005G012082P05LogArgument = q11EdgeS005G012082P05LogK := by
  have hBridge1 : q11EdgeS005G012082P05LogArgument = N3.frac (199990433291784131698209892160220920818649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (160143965006541049623742460727304506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-38096423078558714478911811294103854516151 : Int) * 199990433291784131698209892160220920818649 + (47575443495712677755723289880259283238674 : Int) * 160143965006541049623742460727304506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P05LogArgument.num = (199990433291784131698209892160220920818649 : Int) ∧ q11EdgeS005G012082P05LogArgument.den = (160143965006541049623742460727304506250000 : Nat) := N3.canonical hInt2 (-38096423078558714478911811294103854516151) (47575443495712677755723289880259283238674) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 199990433291784131698209892160220920818649 := by decide +kernel
  have hInt6 : (199990433291784131698209892160220920818649 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 199990433291784131698209892160220920818649 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 160143965006541049623742460727304506250000 := by decide +kernel
  have hInt9 : (160143965006541049623742460727304506250000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 160143965006541049623742460727304506250000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (320287930013082099247484921454609012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (199990433291784131698209892160220920818649 : Int) * 1 * (320287930013082099247484921454609012500000 : Int) = (199990433291784131698209892160220920818649 : Int) * 160143965006541049623742460727304506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P05LogArgument / pow2z (1 : Int)) = N3.frac (199990433291784131698209892160220920818649) (320287930013082099247484921454609012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320287930013082099247484921454609012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (199990433291784131698209892160220920818649 : Int) * 3 ≤ (4 : Int) * 320287930013082099247484921454609012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (320287930013082099247484921454609012500000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (199990433291784131698209892160220920818649 : Int) * 3 < (2 : Int) * 320287930013082099247484921454609012500000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G012082P05LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 199990433291784131698209892160220920818649 : Int) - (Nat.log2 160143965006541049623742460727304506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G012082P05LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G012082P05LogDown_exact : rdn (q11EdgeS005G012082P05LogArgument / pow2z q11EdgeS005G012082P05LogK) = q11EdgeS005G012082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogArgument = N3.frac (199990433291784131698209892160220920818649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (199990433291784131698209892160220920818649 : Int) * 1 * (160143965006541049623742460727304506250000 : Int) = (199990433291784131698209892160220920818649 : Int) * 160143965006541049623742460727304506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P05LogArgument / pow2z q11EdgeS005G012082P05LogK) = N3.frac (199990433291784131698209892160220920818649) (160143965006541049623742460727304506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160143965006541049623742460727304506250000 : Nat) := by decide +kernel
  have hInt17 : (1373088313626 : Int) * 160143965006541049623742460727304506250000 ≤ (199990433291784131698209892160220920818649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (199990433291784131698209892160220920818649 : Int) * 1099511627776 < ((1373088313626 : Int)+1) * 160143965006541049623742460727304506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P05LogArgument / pow2z q11EdgeS005G012082P05LogK)) = N3.frac (1373088313626) 1099511627776 := root129_rdn_cert (1373088313626 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P05LogDown = N3.frac (686544156813) (549755813888) := by simp only [q11EdgeS005G012082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1373088313626 : Int) * 549755813888 = (686544156813 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P05LogArgument / pow2z q11EdgeS005G012082P05LogK)) = q11EdgeS005G012082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P05LogUp_exact : rup (q11EdgeS005G012082P05LogArgument / pow2z q11EdgeS005G012082P05LogK) = q11EdgeS005G012082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G012082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogArgument = N3.frac (199990433291784131698209892160220920818649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (199990433291784131698209892160220920818649 : Int) * 1 * (160143965006541049623742460727304506250000 : Int) = (199990433291784131698209892160220920818649 : Int) * 160143965006541049623742460727304506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P05LogArgument / pow2z q11EdgeS005G012082P05LogK) = N3.frac (199990433291784131698209892160220920818649) (160143965006541049623742460727304506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160143965006541049623742460727304506250000 : Nat) := by decide +kernel
  have hInt17 : ((1373088313627 : Int)-1) * 160143965006541049623742460727304506250000 < (199990433291784131698209892160220920818649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (199990433291784131698209892160220920818649 : Int) * 1099511627776 ≤ (1373088313627 : Int) * 160143965006541049623742460727304506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P05LogArgument / pow2z q11EdgeS005G012082P05LogK)) = N3.frac (1373088313627) 1099511627776 := root129_rup_cert (1373088313627 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P05LogUp = N3.frac (1373088313627) (1099511627776) := by simp only [q11EdgeS005G012082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1373088313627 : Int) * 1099511627776 = (1373088313627 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P05LogArgument / pow2z q11EdgeS005G012082P05LogK)) = q11EdgeS005G012082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P05LogY_exact : logCoordinate q11EdgeS005G012082P05LogDown = q11EdgeS005G012082P05LogY := by
  have hBridge1 : q11EdgeS005G012082P05LogDown = N3.frac (686544156813) (549755813888) := by simp only [q11EdgeS005G012082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((686544156813 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (136788342925 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P05LogDown - (1 : Rat)) = N3.frac (136788342925) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((686544156813 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1236299970701 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P05LogDown + (1 : Rat)) = N3.frac (1236299970701) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (136788342925 : Int) * 549755813888 * (1236299970701 : Int) = (136788342925 : Int) * 549755813888 * (1236299970701 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P05LogDown - (1 : Rat)) / (q11EdgeS005G012082P05LogDown + (1 : Rat))) = N3.frac (136788342925) (1236299970701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P05LogDown = ((q11EdgeS005G012082P05LogDown - (1 : Rat)) / (q11EdgeS005G012082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P05LogDown = N3.frac (136788342925) (1236299970701) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (136788342925 : Int) * 1236299970701 = (136788342925 : Int) * 1236299970701 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P05LogDown = q11EdgeS005G012082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P05LogH0 : Rat := ((5804348762506473644144243150949539243747633002167911641894520962011933574655425206693768034311277916971886142535773501951068 : Rat) / 5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693)
def q11EdgeS005G012082P05LogH1 : Rat := ((1270015773086784185191572611556700246514386926923971814669411302991751249379464841311674338118417831 : Rat) / 3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493)
def q11EdgeS005G012082P05LogH2 : Rat := ((2496282097094704370672399688985682423191451849739916674801899046355421443168 : Rat) / 12372184638753405649060395528626902816033633739841156792168433859933808606465)
def q11EdgeS005G012082P05LogH3 : Rat := ((233500187926675306147649672084915390743089017224799 : Rat) / 1618932234675364346422729757651081268742448016201093)
def q11EdgeS005G012082P05LogH4 : Rat := ((16981213249949734620746036 : Rat) / 151315324137974052384708699)
def q11EdgeS005G012082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P05LogP1 : Rat := ((18711050760167397555625 : Rat) / 1528437617555293458431401)
def q11EdgeS005G012082P05LogP2 : Rat := ((350103420549560945920826618991629224969140625 : Rat) / 2336121550758101509989509029799540070335422822801)
def q11EdgeS005G012082P05LogP3 : Rat := ((6550802873211068411654149705625663634295681602549272356681884765625 : Rat) / 3570616057360290230609060758622482775190081887400045250265060277037174201)
def q11EdgeS005G012082P05LogP4 : Rat := ((122572405080502733632650130353406405743602124717747131485699601983211008770483551025390625 : Rat) / 5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601)
def q11EdgeS005G012082P05LogP5 : Rat := ((2293458493257086856316829271319440105289692750551313206233626729687219440910347838137903416294045352935791015625 : Rat) / 8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001)
def q11EdgeS005G012082P05LogP6 : Rat := ((42913018283670389243971651022367608795424509752538726585445310859927652509360642163865946055128081868073660702435669958591461181640625 : Rat) / 12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401)
theorem q11EdgeS005G012082P05LogH6_exact : hsum (q11EdgeS005G012082P05LogY ^ 2) 6 0 = q11EdgeS005G012082P05LogH6 := by
  have hBridge1 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge8 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P05LogH5_exact : hsum (q11EdgeS005G012082P05LogY ^ 2) 5 1 = q11EdgeS005G012082P05LogH5 := by
  have hBridge1 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge8 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18711050760167397555625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1528437617555293458431401 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH6)) = q11EdgeS005G012082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 5 0 q11EdgeS005G012082P05LogH6 q11EdgeS005G012082P05LogH5 q11EdgeS005G012082P05LogH6_exact hBridge32
theorem q11EdgeS005G012082P05LogH4_exact : hsum (q11EdgeS005G012082P05LogY ^ 2) 4 2 = q11EdgeS005G012082P05LogH4 := by
  have hBridge1 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge8 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogH4 = N3.frac (16981213249949734620746036) (151315324137974052384708699) := by simp only [q11EdgeS005G012082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16812813793108228042745411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18711050760167397555625 : Int) * (1 : Int) * (16812813793108228042745411 : Int) = (18711050760167397555625 : Int) * 1528437617555293458431401 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH5) = N3.frac (18711050760167397555625) (16812813793108228042745411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16812813793108228042745411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (151315324137974052384708699 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16812813793108228042745411 + (18711050760167397555625 : Int) * 9) * (151315324137974052384708699 : Int) = (16981213249949734620746036 : Int) * 9 * 16812813793108228042745411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH5)) = N3.frac (16981213249949734620746036) (151315324137974052384708699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151315324137974052384708699 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (151315324137974052384708699 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16981213249949734620746036 : Int) * 151315324137974052384708699 = (16981213249949734620746036 : Int) * 151315324137974052384708699 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH5)) = q11EdgeS005G012082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 4 1 q11EdgeS005G012082P05LogH5 q11EdgeS005G012082P05LogH4 q11EdgeS005G012082P05LogH5_exact hBridge32
theorem q11EdgeS005G012082P05LogH3_exact : hsum (q11EdgeS005G012082P05LogY ^ 2) 3 3 = q11EdgeS005G012082P05LogH3 := by
  have hBridge1 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge8 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogH3 = N3.frac (233500187926675306147649672084915390743089017224799) (1618932234675364346422729757651081268742448016201093) := by simp only [q11EdgeS005G012082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P05LogH4 = N3.frac (16981213249949734620746036) (151315324137974052384708699) := by simp only [q11EdgeS005G012082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (151315324137974052384708699 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (231276033525052049488961393950154466963206859457299 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18711050760167397555625 : Int) * (16981213249949734620746036 : Int) * (231276033525052049488961393950154466963206859457299 : Int) = (317736343089036665526896876394417682840308252500 : Int) * 1528437617555293458431401 * 151315324137974052384708699 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH4) = N3.frac (317736343089036665526896876394417682840308252500) (231276033525052049488961393950154466963206859457299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (231276033525052049488961393950154466963206859457299 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1618932234675364346422729757651081268742448016201093 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 231276033525052049488961393950154466963206859457299 + (317736343089036665526896876394417682840308252500 : Int) * 7) * (1618932234675364346422729757651081268742448016201093 : Int) = (233500187926675306147649672084915390743089017224799 : Int) * 7 * 231276033525052049488961393950154466963206859457299 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH4)) = N3.frac (233500187926675306147649672084915390743089017224799) (1618932234675364346422729757651081268742448016201093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1618932234675364346422729757651081268742448016201093 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1618932234675364346422729757651081268742448016201093 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (233500187926675306147649672084915390743089017224799 : Int) * 1618932234675364346422729757651081268742448016201093 = (233500187926675306147649672084915390743089017224799 : Int) * 1618932234675364346422729757651081268742448016201093 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH4)) = q11EdgeS005G012082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 3 2 q11EdgeS005G012082P05LogH4 q11EdgeS005G012082P05LogH3 q11EdgeS005G012082P05LogH4_exact hBridge32
theorem q11EdgeS005G012082P05LogH2_exact : hsum (q11EdgeS005G012082P05LogY ^ 2) 2 4 = q11EdgeS005G012082P05LogH2 := by
  have hBridge1 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge8 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogH2 = N3.frac (2496282097094704370672399688985682423191451849739916674801899046355421443168) (12372184638753405649060395528626902816033633739841156792168433859933808606465) := by simp only [q11EdgeS005G012082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P05LogH3 = N3.frac (233500187926675306147649672084915390743089017224799) (1618932234675364346422729757651081268742448016201093) := by simp only [q11EdgeS005G012082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1618932234675364346422729757651081268742448016201093 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2474436927750681129812079105725380563206726747968231358433686771986761721293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18711050760167397555625 : Int) * (233500187926675306147649672084915390743089017224799 : Int) * (2474436927750681129812079105725380563206726747968231358433686771986761721293 : Int) = (4369033868804648172064116652060371996945020354337063273642454873731944375 : Int) * 1528437617555293458431401 * 1618932234675364346422729757651081268742448016201093 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH3) = N3.frac (4369033868804648172064116652060371996945020354337063273642454873731944375) (2474436927750681129812079105725380563206726747968231358433686771986761721293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2474436927750681129812079105725380563206726747968231358433686771986761721293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12372184638753405649060395528626902816033633739841156792168433859933808606465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2474436927750681129812079105725380563206726747968231358433686771986761721293 + (4369033868804648172064116652060371996945020354337063273642454873731944375 : Int) * 5) * (12372184638753405649060395528626902816033633739841156792168433859933808606465 : Int) = (2496282097094704370672399688985682423191451849739916674801899046355421443168 : Int) * 5 * 2474436927750681129812079105725380563206726747968231358433686771986761721293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH3)) = N3.frac (2496282097094704370672399688985682423191451849739916674801899046355421443168) (12372184638753405649060395528626902816033633739841156792168433859933808606465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12372184638753405649060395528626902816033633739841156792168433859933808606465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12372184638753405649060395528626902816033633739841156792168433859933808606465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2496282097094704370672399688985682423191451849739916674801899046355421443168 : Int) * 12372184638753405649060395528626902816033633739841156792168433859933808606465 = (2496282097094704370672399688985682423191451849739916674801899046355421443168 : Int) * 12372184638753405649060395528626902816033633739841156792168433859933808606465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH3)) = q11EdgeS005G012082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 2 3 q11EdgeS005G012082P05LogH3 q11EdgeS005G012082P05LogH2 q11EdgeS005G012082P05LogH3_exact hBridge32
theorem q11EdgeS005G012082P05LogH1_exact : hsum (q11EdgeS005G012082P05LogY ^ 2) 1 5 = q11EdgeS005G012082P05LogH1 := by
  have hBridge1 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge8 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogH1 = N3.frac (1270015773086784185191572611556700246514386926923971814669411302991751249379464841311674338118417831) (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493) := by simp only [q11EdgeS005G012082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P05LogH2 = N3.frac (2496282097094704370672399688985682423191451849739916674801899046355421443168) (12372184638753405649060395528626902816033633739841156792168433859933808606465) := by simp only [q11EdgeS005G012082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12372184638753405649060395528626902816033633739841156792168433859933808606465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18711050760167397555625 : Int) * (2496282097094704370672399688985682423191451849739916674801899046355421443168 : Int) * (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 : Int) = (9341612206087226705609845667480376075832854046368849910286018568820979911155363864446606611244000 : Int) * 1528437617555293458431401 * 12372184638753405649060395528626902816033633739841156792168433859933808606465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH2) = N3.frac (9341612206087226705609845667480376075832854046368849910286018568820979911155363864446606611244000) (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 + (9341612206087226705609845667480376075832854046368849910286018568820979911155363864446606611244000 : Int) * 3) * (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 : Int) = (1270015773086784185191572611556700246514386926923971814669411302991751249379464841311674338118417831 : Int) * 3 * 3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH2)) = N3.frac (1270015773086784185191572611556700246514386926923971814669411302991751249379464841311674338118417831) (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1270015773086784185191572611556700246514386926923971814669411302991751249379464841311674338118417831 : Int) * 3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 = (1270015773086784185191572611556700246514386926923971814669411302991751249379464841311674338118417831 : Int) * 3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH2)) = q11EdgeS005G012082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 1 4 q11EdgeS005G012082P05LogH2 q11EdgeS005G012082P05LogH1 q11EdgeS005G012082P05LogH2_exact hBridge32
theorem q11EdgeS005G012082P05LogH0_exact : hsum (q11EdgeS005G012082P05LogY ^ 2) 0 6 = q11EdgeS005G012082P05LogH0 := by
  have hBridge1 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge8 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P05LogH0 = N3.frac (5804348762506473644144243150949539243747633002167911641894520962011933574655425206693768034311277916971886142535773501951068) (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693) := by simp only [q11EdgeS005G012082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P05LogH1 = N3.frac (1270015773086784185191572611556700246514386926923971814669411302991751249379464841311674338118417831) (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493) := by simp only [q11EdgeS005G012082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (18711050760167397555625 : Int) * (1270015773086784185191572611556700246514386926923971814669411302991751249379464841311674338118417831 : Int) * (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 : Int) = (23763329596440058310304677792656157508159496107312190583051195891588452458011150556102245733629321729707164466701814349375 : Int) * 1528437617555293458431401 * 3782022482642090875457888297667659611315662218632808894277375853268790808404928432341683194521521493 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH1) = N3.frac (23763329596440058310304677792656157508159496107312190583051195891588452458011150556102245733629321729707164466701814349375) (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 + (23763329596440058310304677792656157508159496107312190583051195891588452458011150556102245733629321729707164466701814349375 : Int) * 1) * (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 : Int) = (5804348762506473644144243150949539243747633002167911641894520962011933574655425206693768034311277916971886142535773501951068 : Int) * 1 * 5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH1)) = N3.frac (5804348762506473644144243150949539243747633002167911641894520962011933574655425206693768034311277916971886142535773501951068) (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5804348762506473644144243150949539243747633002167911641894520962011933574655425206693768034311277916971886142535773501951068 : Int) * 5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 = (5804348762506473644144243150949539243747633002167911641894520962011933574655425206693768034311277916971886142535773501951068 : Int) * 5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P05LogY ^ 2) * q11EdgeS005G012082P05LogH1)) = q11EdgeS005G012082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 0 5 q11EdgeS005G012082P05LogH1 q11EdgeS005G012082P05LogH0 q11EdgeS005G012082P05LogH1_exact hBridge32
theorem q11EdgeS005G012082P05LogP0_exact : (q11EdgeS005G012082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P05LogP0 := by
  have hBridge1 : q11EdgeS005G012082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P05LogP1_exact : (q11EdgeS005G012082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P05LogP1 := by
  have hBridge1 : q11EdgeS005G012082P05LogP1 = N3.frac (18711050760167397555625) (1528437617555293458431401) := by simp only [q11EdgeS005G012082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge10 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (18711050760167397555625 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1 * 1528437617555293458431401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P05LogP0 * (q11EdgeS005G012082P05LogY ^ 2)) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18711050760167397555625 : Int) * 1528437617555293458431401 = (18711050760167397555625 : Int) * 1528437617555293458431401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P05LogP0 * (q11EdgeS005G012082P05LogY ^ 2)) = q11EdgeS005G012082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 0 q11EdgeS005G012082P05LogP0 q11EdgeS005G012082P05LogP1 q11EdgeS005G012082P05LogP0_exact hBridge19
theorem q11EdgeS005G012082P05LogP2_exact : (q11EdgeS005G012082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P05LogP2 := by
  have hBridge1 : q11EdgeS005G012082P05LogP2 = N3.frac (350103420549560945920826618991629224969140625) (2336121550758101509989509029799540070335422822801) := by simp only [q11EdgeS005G012082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P05LogP1 = N3.frac (18711050760167397555625) (1528437617555293458431401) := by simp only [q11EdgeS005G012082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge10 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge9.trans hBridge8
  have hInt11 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2336121550758101509989509029799540070335422822801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18711050760167397555625 : Int) * (18711050760167397555625 : Int) * (2336121550758101509989509029799540070335422822801 : Int) = (350103420549560945920826618991629224969140625 : Int) * 1528437617555293458431401 * 1528437617555293458431401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P05LogP1 * (q11EdgeS005G012082P05LogY ^ 2)) = N3.frac (350103420549560945920826618991629224969140625) (2336121550758101509989509029799540070335422822801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2336121550758101509989509029799540070335422822801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2336121550758101509989509029799540070335422822801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (350103420549560945920826618991629224969140625 : Int) * 2336121550758101509989509029799540070335422822801 = (350103420549560945920826618991629224969140625 : Int) * 2336121550758101509989509029799540070335422822801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P05LogP1 * (q11EdgeS005G012082P05LogY ^ 2)) = q11EdgeS005G012082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 1 q11EdgeS005G012082P05LogP1 q11EdgeS005G012082P05LogP2 q11EdgeS005G012082P05LogP1_exact hBridge19
theorem q11EdgeS005G012082P05LogP3_exact : (q11EdgeS005G012082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P05LogP3 := by
  have hBridge1 : q11EdgeS005G012082P05LogP3 = N3.frac (6550802873211068411654149705625663634295681602549272356681884765625) (3570616057360290230609060758622482775190081887400045250265060277037174201) := by simp only [q11EdgeS005G012082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P05LogP2 = N3.frac (350103420549560945920826618991629224969140625) (2336121550758101509989509029799540070335422822801) := by simp only [q11EdgeS005G012082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge10 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge9.trans hBridge8
  have hInt11 : (2336121550758101509989509029799540070335422822801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3570616057360290230609060758622482775190081887400045250265060277037174201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (350103420549560945920826618991629224969140625 : Int) * (18711050760167397555625 : Int) * (3570616057360290230609060758622482775190081887400045250265060277037174201 : Int) = (6550802873211068411654149705625663634295681602549272356681884765625 : Int) * 2336121550758101509989509029799540070335422822801 * 1528437617555293458431401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P05LogP2 * (q11EdgeS005G012082P05LogY ^ 2)) = N3.frac (6550802873211068411654149705625663634295681602549272356681884765625) (3570616057360290230609060758622482775190081887400045250265060277037174201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3570616057360290230609060758622482775190081887400045250265060277037174201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3570616057360290230609060758622482775190081887400045250265060277037174201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6550802873211068411654149705625663634295681602549272356681884765625 : Int) * 3570616057360290230609060758622482775190081887400045250265060277037174201 = (6550802873211068411654149705625663634295681602549272356681884765625 : Int) * 3570616057360290230609060758622482775190081887400045250265060277037174201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P05LogP2 * (q11EdgeS005G012082P05LogY ^ 2)) = q11EdgeS005G012082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 2 q11EdgeS005G012082P05LogP2 q11EdgeS005G012082P05LogP3 q11EdgeS005G012082P05LogP2_exact hBridge19
theorem q11EdgeS005G012082P05LogP4_exact : (q11EdgeS005G012082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P05LogP4 := by
  have hBridge1 : q11EdgeS005G012082P05LogP4 = N3.frac (122572405080502733632650130353406405743602124717747131485699601983211008770483551025390625) (5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601) := by simp only [q11EdgeS005G012082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P05LogP3 = N3.frac (6550802873211068411654149705625663634295681602549272356681884765625) (3570616057360290230609060758622482775190081887400045250265060277037174201) := by simp only [q11EdgeS005G012082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge10 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge9.trans hBridge8
  have hInt11 : (3570616057360290230609060758622482775190081887400045250265060277037174201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6550802873211068411654149705625663634295681602549272356681884765625 : Int) * (18711050760167397555625 : Int) * (5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601 : Int) = (122572405080502733632650130353406405743602124717747131485699601983211008770483551025390625 : Int) * 3570616057360290230609060758622482775190081887400045250265060277037174201 * 1528437617555293458431401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P05LogP3 * (q11EdgeS005G012082P05LogY ^ 2)) = N3.frac (122572405080502733632650130353406405743602124717747131485699601983211008770483551025390625) (5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (122572405080502733632650130353406405743602124717747131485699601983211008770483551025390625 : Int) * 5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601 = (122572405080502733632650130353406405743602124717747131485699601983211008770483551025390625 : Int) * 5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P05LogP3 * (q11EdgeS005G012082P05LogY ^ 2)) = q11EdgeS005G012082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 3 q11EdgeS005G012082P05LogP3 q11EdgeS005G012082P05LogP4 q11EdgeS005G012082P05LogP3_exact hBridge19
theorem q11EdgeS005G012082P05LogP5_exact : (q11EdgeS005G012082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P05LogP5 := by
  have hBridge1 : q11EdgeS005G012082P05LogP5 = N3.frac (2293458493257086856316829271319440105289692750551313206233626729687219440910347838137903416294045352935791015625) (8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001) := by simp only [q11EdgeS005G012082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P05LogP4 = N3.frac (122572405080502733632650130353406405743602124717747131485699601983211008770483551025390625) (5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601) := by simp only [q11EdgeS005G012082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge10 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge9.trans hBridge8
  have hInt11 : (5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122572405080502733632650130353406405743602124717747131485699601983211008770483551025390625 : Int) * (18711050760167397555625 : Int) * (8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001 : Int) = (2293458493257086856316829271319440105289692750551313206233626729687219440910347838137903416294045352935791015625 : Int) * 5457463899916437049722782536316969136097636679123822358264611620878486015014326742195791045485601 * 1528437617555293458431401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P05LogP4 * (q11EdgeS005G012082P05LogY ^ 2)) = N3.frac (2293458493257086856316829271319440105289692750551313206233626729687219440910347838137903416294045352935791015625) (8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2293458493257086856316829271319440105289692750551313206233626729687219440910347838137903416294045352935791015625 : Int) * 8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001 = (2293458493257086856316829271319440105289692750551313206233626729687219440910347838137903416294045352935791015625 : Int) * 8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P05LogP4 * (q11EdgeS005G012082P05LogY ^ 2)) = q11EdgeS005G012082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 4 q11EdgeS005G012082P05LogP4 q11EdgeS005G012082P05LogP5 q11EdgeS005G012082P05LogP4_exact hBridge19
theorem q11EdgeS005G012082P05LogP6_exact : (q11EdgeS005G012082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P05LogP6 := by
  have hBridge1 : q11EdgeS005G012082P05LogP6 = N3.frac (42913018283670389243971651022367608795424509752538726585445310859927652509360642163865946055128081868073660702435669958591461181640625) (12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401) := by simp only [q11EdgeS005G012082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P05LogP5 = N3.frac (2293458493257086856316829271319440105289692750551313206233626729687219440910347838137903416294045352935791015625) (8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001) := by simp only [q11EdgeS005G012082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge10 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge9.trans hBridge8
  have hInt11 : (8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2293458493257086856316829271319440105289692750551313206233626729687219440910347838137903416294045352935791015625 : Int) * (18711050760167397555625 : Int) * (12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401 : Int) = (42913018283670389243971651022367608795424509752538726585445310859927652509360642163865946055128081868073660702435669958591461181640625 : Int) * 8341393121082299546657919874685256978700538969784414792657243529755187766518635001641653374570921493855958121311791757001 * 1528437617555293458431401 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P05LogP5 * (q11EdgeS005G012082P05LogY ^ 2)) = N3.frac (42913018283670389243971651022367608795424509752538726585445310859927652509360642163865946055128081868073660702435669958591461181640625) (12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42913018283670389243971651022367608795424509752538726585445310859927652509360642163865946055128081868073660702435669958591461181640625 : Int) * 12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401 = (42913018283670389243971651022367608795424509752538726585445310859927652509360642163865946055128081868073660702435669958591461181640625 : Int) * 12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P05LogP5 * (q11EdgeS005G012082P05LogY ^ 2)) = q11EdgeS005G012082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05LogY ^ 2) 5 q11EdgeS005G012082P05LogP5 q11EdgeS005G012082P05LogP6 q11EdgeS005G012082P05LogP5_exact hBridge19
def q11EdgeS005G012082P05LogPositive : QI := ⟨((122153729683 : Rat) / 549755813888), ((122153729685 : Rat) / 549755813888)⟩
theorem q11EdgeS005G012082P05LogPositive_exact : logPos q11EdgeS005G012082P05LogArgument q11EdgeS005G012082P05LogK = q11EdgeS005G012082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P05LogArgument q11EdgeS005G012082P05LogK q11EdgeS005G012082P05LogDown q11EdgeS005G012082P05LogUp q11EdgeS005G012082P05LogY q11EdgeS005G012082P05LogH0 q11EdgeS005G012082P05LogP6 q11EdgeS005G012082P05LogPositive
    q11EdgeS005G012082P05LogDown_exact q11EdgeS005G012082P05LogUp_exact q11EdgeS005G012082P05LogY_exact q11EdgeS005G012082P05LogH0_exact q11EdgeS005G012082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P05LogDown = N3.frac (686544156813) (549755813888) := by simp only [q11EdgeS005G012082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P05LogUp = N3.frac (1373088313627) (1099511627776) := by simp only [q11EdgeS005G012082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P05LogY = N3.frac (136788342925) (1236299970701) := by simp only [q11EdgeS005G012082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P05LogH0 = N3.frac (5804348762506473644144243150949539243747633002167911641894520962011933574655425206693768034311277916971886142535773501951068) (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693) := by simp only [q11EdgeS005G012082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P05LogP6 = N3.frac (42913018283670389243971651022367608795424509752538726585445310859927652509360642163865946055128081868073660702435669958591461181640625) (12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401) := by simp only [q11EdgeS005G012082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (686544156813 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1236299970701 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1236299970701 ≤ (136788342925 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G012082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (136788342925 : Int) * (5804348762506473644144243150949539243747633002167911641894520962011933574655425206693768034311277916971886142535773501951068 : Int) * (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 : Int) = (793967248982034899367677150296668113444496385257591566102567530030289267752287391884916147337774249901730039249238814865010846153993900 : Int) * 1236299970701 * 5780585432910033585833938473156883086239473506060599451311469766120345122197414056137665788577648595242178978069071687601693 := by decide +kernel
  have hBridge21 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0) = N3.frac (793967248982034899367677150296668113444496385257591566102567530030289267752287391884916147337774249901730039249238814865010846153993900) (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (793967248982034899367677150296668113444496385257591566102567530030289267752287391884916147337774249901730039249238814865010846153993900 : Int) * (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 : Int) = (1587934497964069798735354300593336226888992770515183132205135060060578535504574783769832294675548499803460078498477629730021692307987800 : Int) * 1 * 7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) = N3.frac (1587934497964069798735354300593336226888992770515183132205135060060578535504574783769832294675548499803460078498477629730021692307987800) (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (15761958016108832750128676419457823642280313489546594651819010771233356407573436150666960902886347158727506768524366598645915115553057396012229905485859839101 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (136788342925 : Int) * (42913018283670389243971651022367608795424509752538726585445310859927652509360642163865946055128081868073660702435669958591461181640625 : Int) * (15761958016108832750128676419457823642280313489546594651819010771233356407573436150666960902886347158727506768524366598645915115553057396012229905485859839101 : Int) = (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125 : Int) * 1236299970701 * 12749299029079143414315699519124406578586347840773275126292322815232647877598306492291306980934522683109347942202662749528214037030009275219988401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) = N3.frac (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125) (15761958016108832750128676419457823642280313489546594651819010771233356407573436150666960902886347158727506768524366598645915115553057396012229905485859839101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1236299970701 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (136788342925 : Int) * (136788342925 : Int) * (1528437617555293458431401 : Int) = (18711050760167397555625 : Int) * 1236299970701 * 1236299970701 := by decide +kernel
  have hBridge36 : (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) = N3.frac (18711050760167397555625) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G012082P05LogY ^ 2) = (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogY) := pow_two q11EdgeS005G012082P05LogY
  have hBridge38 : (q11EdgeS005G012082P05LogY ^ 2) = N3.frac (18711050760167397555625) (1528437617555293458431401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1528437617555293458431401 - (18711050760167397555625 : Int) * 1) * (1528437617555293458431401 : Int) = (1509726566795126060875776 : Int) * 1 * 1528437617555293458431401 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2)) = N3.frac (1509726566795126060875776) (1528437617555293458431401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (15761958016108832750128676419457823642280313489546594651819010771233356407573436150666960902886347158727506768524366598645915115553057396012229905485859839101 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1528437617555293458431401 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (15569000977410215062830463672616599912862385361010531066431831693324231658471383600817616769289816293161840529131954289180587781211654939721335125260921470976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1509726566795126060875776 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125 : Int) * 1528437617555293458431401 * (15569000977410215062830463672616599912862385361010531066431831693324231658471383600817616769289816293161840529131954289180587781211654939721335125260921470976 : Int) = (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125 : Int) * 15761958016108832750128676419457823642280313489546594651819010771233356407573436150666960902886347158727506768524366598645915115553057396012229905485859839101 * (1509726566795126060875776 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))) = N3.frac (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125) (15569000977410215062830463672616599912862385361010531066431831693324231658471383600817616769289816293161840529131954289180587781211654939721335125260921470976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15569000977410215062830463672616599912862385361010531066431831693324231658471383600817616769289816293161840529131954289180587781211654939721335125260921470976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125 : Int) * (7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488 : Int) = (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125 : Int) * 1 * 15569000977410215062830463672616599912862385361010531066431831693324231658471383600817616769289816293161840529131954289180587781211654939721335125260921470976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2)))) = N3.frac (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125) (7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G012082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G012082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G012082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G012082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1373088313627 : Int) * 549755813888 - (686544156813 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G012082P05LogUp - q11EdgeS005G012082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1373088313626 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (686544156813 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1373088313626 : Int) = (1 : Int) * 1099511627776 * (686544156813 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G012082P05LogUp - q11EdgeS005G012082P05LogDown) / q11EdgeS005G012082P05LogDown) = N3.frac (1) (1373088313626) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1587934497964069798735354300593336226888992770515183132205135060060578535504574783769832294675548499803460078498477629730021692307987800 : Int) * 7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488 - (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125 : Int) * 7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793) * (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) = (399557816316450228334651253894694340815269093557474565782353361399979591109241543305195062795815946792813041041489135812976863112384060361596446962817503791925 : Int) * 7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 * 7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) = N3.frac (399557816316450228334651253894694340815269093557474565782353361399979591109241543305195062795815946792813041041489135812976863112384060361596446962817503791925) (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G012082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((399557816316450228334651253894694340815269093557474565782353361399979591109241543305195062795815946792813041041489135812976863112384060361596446962817503791925 : Int) * 1 + (0 : Int) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728) * (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) = (399557816316450228334651253894694340815269093557474565782353361399979591109241543305195062795815946792813041041489135812976863112384060361596446962817503791925 : Int) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) + ((q11EdgeS005G012082P05LogK : Rat) * L2.lo)) = N3.frac (399557816316450228334651253894694340815269093557474565782353361399979591109241543305195062795815946792813041041489135812976863112384060361596446962817503791925) (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1587934497964069798735354300593336226888992770515183132205135060060578535504574783769832294675548499803460078498477629730021692307987800 : Int) * 7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488 + (5870000660933500131572625689026047317320774010980274221512707495741010372140660292809109072718411017367534509324866805047929342091083526611328125 : Int) * 7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793) * (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) = (399557816319162168640002530955480893883599127418076763375426248090318461972273890097124047851093755184408946931512936756284951576316203717642527552111937385675 : Int) * 7146537601341301923335424103015291234494343551812384847586866747879829997012671262340961783641077018761379678586191448936241680857996793 * 7784500488705107531415231836308299956431192680505265533215915846662115829235691800408808384644908146580920264565977144590293890605827469860667562630460735488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) = N3.frac (399557816319162168640002530955480893883599127418076763375426248090318461972273890097124047851093755184408946931512936756284951576316203717642527552111937385675) (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1373088313626 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((399557816319162168640002530955480893883599127418076763375426248090318461972273890097124047851093755184408946931512936756284951576316203717642527552111937385675 : Int) * 1373088313626 + (1 : Int) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728) * (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) = (399557816320471785505171391861925162502724068680586360075245882200106260892860716643266307083919503120917715085018955066572596751372246896669179944474940339403 : Int) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 * 1373088313626 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) + ((q11EdgeS005G012082P05LogUp - q11EdgeS005G012082P05LogDown) / q11EdgeS005G012082P05LogDown)) = N3.frac (399557816320471785505171391861925162502724068680586360075245882200106260892860716643266307083919503120917715085018955066572596751372246896669179944474940339403) (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G012082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((399557816320471785505171391861925162502724068680586360075245882200106260892860716643266307083919503120917715085018955066572596751372246896669179944474940339403 : Int) * 1 + (0 : Int) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728) * (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Int) = (399557816320471785505171391861925162502724068680586360075245882200106260892860716643266307083919503120917715085018955066572596751372246896669179944474940339403 : Int) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) + ((q11EdgeS005G012082P05LogUp - q11EdgeS005G012082P05LogDown) / q11EdgeS005G012082P05LogDown)) + ((q11EdgeS005G012082P05LogK : Rat) * L2.hi)) = N3.frac (399557816320471785505171391861925162502724068680586360075245882200106260892860716643266307083919503120917715085018955066572596751372246896669179944474940339403) (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Nat) := by decide +kernel
  have hInt113 : (244307459366 : Int) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 ≤ (399557816316450228334651253894694340815269093557474565782353361399979591109241543305195062795815946792813041041489135812976863112384060361596446962817503791925 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (399557816316450228334651253894694340815269093557474565782353361399979591109241543305195062795815946792813041041489135812976863112384060361596446962817503791925 : Int) * 1099511627776 < ((244307459366 : Int)+1) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) + ((q11EdgeS005G012082P05LogK : Rat) * L2.lo))) = N3.frac (244307459366) 1099511627776 := root129_rdn_cert (244307459366 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 : Nat) := by decide +kernel
  have hInt117 : ((244307459370 : Int)-1) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 < (399557816320471785505171391861925162502724068680586360075245882200106260892860716643266307083919503120917715085018955066572596751372246896669179944474940339403 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (399557816320471785505171391861925162502724068680586360075245882200106260892860716643266307083919503120917715085018955066572596751372246896669179944474940339403 : Int) * 1099511627776 ≤ (244307459370 : Int) * 1798219612890879839756918554187217289935605509196716338172876560578948756553444805894434736852973781860192581114740720400357888729946145537814206967636429897728 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) + ((q11EdgeS005G012082P05LogUp - q11EdgeS005G012082P05LogDown) / q11EdgeS005G012082P05LogDown)) + ((q11EdgeS005G012082P05LogK : Rat) * L2.hi))) = N3.frac (244307459370) 1099511627776 := root129_rup_cert (244307459370 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G012082P05LogPositive.lo = N3.frac (122153729683) (549755813888) := by simp only [q11EdgeS005G012082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G012082P05LogPositive.hi = N3.frac (122153729685) (549755813888) := by simp only [q11EdgeS005G012082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (244307459366 : Int) * 549755813888 = (122153729683 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) + ((q11EdgeS005G012082P05LogK : Rat) * L2.lo))) = q11EdgeS005G012082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (244307459370 : Int) * 549755813888 = (122153729685 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G012082P05LogY * q11EdgeS005G012082P05LogP6) / ((1 : Rat) - (q11EdgeS005G012082P05LogY ^ 2))))) + ((q11EdgeS005G012082P05LogUp - q11EdgeS005G012082P05LogDown) / q11EdgeS005G012082P05LogDown)) + ((q11EdgeS005G012082P05LogK : Rat) * L2.hi))) = q11EdgeS005G012082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G012082P05LogValue : QI := ⟨((122153729683 : Rat) / 549755813888), ((122153729685 : Rat) / 549755813888)⟩
theorem q11EdgeS005G012082P05LogValue_exact : logI q11EdgeS005G012082P05LogArgument = q11EdgeS005G012082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P05LogArgument q11EdgeS005G012082P05LogK q11EdgeS005G012082P05LogPositive q11EdgeS005G012082P05LogValue q11EdgeS005G012082P05LogK_exact q11EdgeS005G012082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P05LogArgument = N3.frac (199990433291784131698209892160220920818649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (160143965006541049623742460727304506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 160143965006541049623742460727304506250000 < (199990433291784131698209892160220920818649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P05LogPositive.lo = N3.frac (122153729683) (549755813888) := by simp only [q11EdgeS005G012082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P05LogPositive.hi = N3.frac (122153729685) (549755813888) := by simp only [q11EdgeS005G012082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P05LogValue.lo = N3.frac (122153729683) (549755813888) := by simp only [q11EdgeS005G012082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P05LogValue.hi = N3.frac (122153729685) (549755813888) := by simp only [q11EdgeS005G012082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (122153729683 : Int) * 549755813888 = (122153729683 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P05LogPositive.lo = q11EdgeS005G012082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (122153729685 : Int) * 549755813888 = (122153729685 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P05LogPositive.hi = q11EdgeS005G012082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P05AtanMagnitude : Rat := ((10795699674119914907 : Rat) / 447072573706250000000)
def q11EdgeS005G012082P05AtanReduced : Rat := ((10795699674119914907 : Rat) / 447072573706250000000)
def q11EdgeS005G012082P05AtanRatio : Rat := ((10795699674119914907 : Rat) / 447072573706250000000)
def q11EdgeS005G012082P05AtanDown : Rat := ((26550493185 : Rat) / 1099511627776)
def q11EdgeS005G012082P05AtanUp : Rat := ((13275246593 : Rat) / 549755813888)
def q11EdgeS005G012082P05AtanIndex : Nat := 0
theorem q11EdgeS005G012082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P05AtanArgument = q11EdgeS005G012082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P05AtanArgument = N3.frac (-10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-10795699674119914907 : Int) * 1 < (0 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G012082P05AtanArgument) = N3.frac (10795699674119914907) (447072573706250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-10795699674119914907) (447072573706250000000))
  have hBridge8 : q11EdgeS005G012082P05AtanMagnitude = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10795699674119914907 : Int) * 447072573706250000000 = (10795699674119914907 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G012082P05AtanArgument) = q11EdgeS005G012082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G012082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P05AtanMagnitude = q11EdgeS005G012082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P05AtanMagnitude = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (10795699674119914907 : Int) * 1 ≤ (1 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P05AtanReduced = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10795699674119914907 : Int) * 447072573706250000000 = (10795699674119914907 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P05AtanMagnitude = q11EdgeS005G012082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P05AtanIndex_exact : atIdx q11EdgeS005G012082P05AtanReduced = q11EdgeS005G012082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P05AtanReduced = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (10795699674119914907 : Int) * 8 < (1 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G012082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G012082P05AtanIndex]
theorem q11EdgeS005G012082P05AtanRatio_exact : (q11EdgeS005G012082P05AtanReduced - (q11EdgeS005G012082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P05AtanReduced * ((q11EdgeS005G012082P05AtanIndex : Rat) / 4)) = q11EdgeS005G012082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P05AtanReduced = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G012082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G012082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G012082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((10795699674119914907 : Int) * 1 - (0 : Int) * 447072573706250000000) * (447072573706250000000 : Int) = (10795699674119914907 : Int) * 447072573706250000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P05AtanReduced - ((q11EdgeS005G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (10795699674119914907) (447072573706250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10795699674119914907 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 447072573706250000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P05AtanReduced * ((q11EdgeS005G012082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P05AtanReduced * ((q11EdgeS005G012082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (10795699674119914907 : Int) * 1 * (447072573706250000000 : Int) = (10795699674119914907 : Int) * 447072573706250000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P05AtanReduced - ((q11EdgeS005G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P05AtanReduced * ((q11EdgeS005G012082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10795699674119914907) (447072573706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P05AtanRatio = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (10795699674119914907 : Int) * 447072573706250000000 = (10795699674119914907 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P05AtanReduced - ((q11EdgeS005G012082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P05AtanReduced * ((q11EdgeS005G012082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P05AtanDown_exact : rdn q11EdgeS005G012082P05AtanRatio = q11EdgeS005G012082P05AtanDown := by
  have hBridge1 : q11EdgeS005G012082P05AtanRatio = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (447072573706250000000 : Nat) := by decide +kernel
  have hInt3 : (26550493185 : Int) * 447072573706250000000 ≤ (10795699674119914907 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (10795699674119914907 : Int) * 1099511627776 < ((26550493185 : Int)+1) * 447072573706250000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P05AtanRatio) = N3.frac (26550493185) 1099511627776 := root129_rdn_cert (26550493185 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26550493185 : Int) * 1099511627776 = (26550493185 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P05AtanRatio) = q11EdgeS005G012082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P05AtanUp_exact : rup q11EdgeS005G012082P05AtanRatio = q11EdgeS005G012082P05AtanUp := by
  have hBridge1 : q11EdgeS005G012082P05AtanRatio = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (447072573706250000000 : Nat) := by decide +kernel
  have hInt3 : ((26550493186 : Int)-1) * 447072573706250000000 < (10795699674119914907 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (10795699674119914907 : Int) * 1099511627776 ≤ (26550493186 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P05AtanRatio) = N3.frac (26550493186) 1099511627776 := root129_rup_cert (26550493186 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P05AtanUp = N3.frac (13275246593) (549755813888) := by simp only [q11EdgeS005G012082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26550493186 : Int) * 549755813888 = (13275246593 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P05AtanRatio) = q11EdgeS005G012082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P05AtanH0 : Rat := ((198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G012082P05AtanH1 : Rat := ((164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G012082P05AtanH2 : Rat := ((135990585680429263989079521451755844674398442521752967689390770456721702877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G012082P05AtanH3 : Rat := ((16069230389120985382127934325653828411932254306311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G012082P05AtanH4 : Rat := ((13291839657565620338769911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G012082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P05AtanP1 : Rat := ((704928688366731444225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G012082P05AtanP2 : Rat := ((496924455682440375786240805783354285850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G012082P05AtanP3 : Rat := ((350296304761574662044365066657462559552415294944843188868890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G012082P05AtanP4 : Rat := ((246933914655289649080870684328573919432835618935123672197184956666792703079812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G012082P05AtanP5 : Rat := ((174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G012082P05AtanP6 : Rat := ((122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G012082P05AtanH6_exact : hsum (-q11EdgeS005G012082P05AtanDown ^ 2) 6 0 = q11EdgeS005G012082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge8 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (-704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P05AtanH5_exact : hsum (-q11EdgeS005G012082P05AtanDown ^ 2) 5 1 = q11EdgeS005G012082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge8 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (-704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-704928688366731444225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH6)) = q11EdgeS005G012082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P05AtanDown ^ 2) 5 0 q11EdgeS005G012082P05AtanH6 q11EdgeS005G012082P05AtanH5 q11EdgeS005G012082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cbe7c69449c1c575 : q11EdgeS005G012082P05AtanH4 = N3.frac (13291839657565620338769911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanH4_exact : hsum (-q11EdgeS005G012082P05AtanDown ^ 2) 4 2 = q11EdgeS005G012082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge8 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (-704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P05AtanH4 = N3.frac (13291839657565620338769911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbe7c69449c1c575
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-704928688366731444225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-704928688366731444225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH5) = N3.frac (-704928688366731444225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-704928688366731444225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291839657565620338769911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH5)) = N3.frac (13291839657565620338769911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291839657565620338769911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291839657565620338769911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH5)) = q11EdgeS005G012082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P05AtanDown ^ 2) 4 1 q11EdgeS005G012082P05AtanH5 q11EdgeS005G012082P05AtanH4 q11EdgeS005G012082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a41fb2b1408c749 : q11EdgeS005G012082P05AtanH3 = N3.frac (16069230389120985382127934325653828411932254306311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanH3_exact : hsum (-q11EdgeS005G012082P05AtanDown ^ 2) 3 3 = q11EdgeS005G012082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge8 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (-704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P05AtanH3 = N3.frac (16069230389120985382127934325653828411932254306311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a41fb2b1408c749
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P05AtanH4 = N3.frac (13291839657565620338769911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cbe7c69449c1c575
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-704928688366731444225 : Int) * (13291839657565620338769911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1041088788420959730371262032183543469000523775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH4) = N3.frac (-1041088788420959730371262032183543469000523775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1041088788420959730371262032183543469000523775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16069230389120985382127934325653828411932254306311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH4)) = N3.frac (16069230389120985382127934325653828411932254306311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16069230389120985382127934325653828411932254306311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16069230389120985382127934325653828411932254306311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH4)) = q11EdgeS005G012082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P05AtanDown ^ 2) 3 2 q11EdgeS005G012082P05AtanH4 q11EdgeS005G012082P05AtanH3 q11EdgeS005G012082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_73b84d35accec49a : q11EdgeS005G012082P05AtanH2 = N3.frac (135990585680429263989079521451755844674398442521752967689390770456721702877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanH2_exact : hsum (-q11EdgeS005G012082P05AtanDown ^ 2) 2 4 = q11EdgeS005G012082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge8 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (-704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P05AtanH2 = N3.frac (135990585680429263989079521451755844674398442521752967689390770456721702877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_73b84d35accec49a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P05AtanH3 = N3.frac (16069230389120985382127934325653828411932254306311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a41fb2b1408c749
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-704928688366731444225 : Int) * (16069230389120985382127934325653828411932254306311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-11327661501265877766877221089776208863563507533938417194581408562003975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH3) = N3.frac (-11327661501265877766877221089776208863563507533938417194581408562003975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-11327661501265877766877221089776208863563507533938417194581408562003975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135990585680429263989079521451755844674398442521752967689390770456721702877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH3)) = N3.frac (135990585680429263989079521451755844674398442521752967689390770456721702877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135990585680429263989079521451755844674398442521752967689390770456721702877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135990585680429263989079521451755844674398442521752967689390770456721702877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH3)) = q11EdgeS005G012082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P05AtanDown ^ 2) 2 3 q11EdgeS005G012082P05AtanH3 q11EdgeS005G012082P05AtanH2 q11EdgeS005G012082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa4d6936d858b01e : q11EdgeS005G012082P05AtanH1 = N3.frac (164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanH1_exact : hsum (-q11EdgeS005G012082P05AtanDown ^ 2) 1 5 = q11EdgeS005G012082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge8 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (-704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P05AtanH1 = N3.frac (164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa4d6936d858b01e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P05AtanH2 = N3.frac (135990585680429263989079521451755844674398442521752967689390770456721702877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_73b84d35accec49a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-704928688366731444225 : Int) * (135990585680429263989079521451755844674398442521752967689390770456721702877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-19172733038785722445642980337064604082605954171125929336496348831355205850037689666196709507065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH2) = N3.frac (-19172733038785722445642980337064604082605954171125929336496348831355205850037689666196709507065) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-19172733038785722445642980337064604082605954171125929336496348831355205850037689666196709507065 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH2)) = N3.frac (164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH2)) = q11EdgeS005G012082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P05AtanDown ^ 2) 1 4 q11EdgeS005G012082P05AtanH2 q11EdgeS005G012082P05AtanH1 q11EdgeS005G012082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e00c83d5859b13e7 : q11EdgeS005G012082P05AtanH0 = N3.frac (198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanH0_exact : hsum (-q11EdgeS005G012082P05AtanDown ^ 2) 0 6 = q11EdgeS005G012082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge8 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (-704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P05AtanH0 = N3.frac (198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e00c83d5859b13e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P05AtanH1 = N3.frac (164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa4d6936d858b01e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-704928688366731444225 : Int) * (164413483566793719177079742434044319012160430358948885497912714755816853267559209282769490565595157 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-38633260440181683701550942463959440265307932712478475625346898894313300949193403060142339050600817882017413341091872775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH1) = N3.frac (-38633260440181683701550942463959440265307932712478475625346898894313300949193403060142339050600817882017413341091872775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-38633260440181683701550942463959440265307932712478475625346898894313300949193403060142339050600817882017413341091872775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH1)) = N3.frac (198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P05AtanDown ^ 2)) * q11EdgeS005G012082P05AtanH1)) = q11EdgeS005G012082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P05AtanDown ^ 2) 0 5 q11EdgeS005G012082P05AtanH1 q11EdgeS005G012082P05AtanH0 q11EdgeS005G012082P05AtanH1_exact hBridge33
theorem q11EdgeS005G012082P05AtanP0_exact : (q11EdgeS005G012082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35be2b4140133ad4 : q11EdgeS005G012082P05AtanP1 = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanP1_exact : (q11EdgeS005G012082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P05AtanP1 = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35be2b4140133ad4
  have hBridge2 : q11EdgeS005G012082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge10 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (704928688366731444225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P05AtanP0 * (q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (704928688366731444225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (704928688366731444225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P05AtanP0 * (q11EdgeS005G012082P05AtanDown ^ 2)) = q11EdgeS005G012082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05AtanDown ^ 2) 0 q11EdgeS005G012082P05AtanP0 q11EdgeS005G012082P05AtanP1 q11EdgeS005G012082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1fc3b84d35498704 : q11EdgeS005G012082P05AtanP2 = N3.frac (496924455682440375786240805783354285850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanP2_exact : (q11EdgeS005G012082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P05AtanP2 = N3.frac (496924455682440375786240805783354285850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fc3b84d35498704
  have hBridge2 : q11EdgeS005G012082P05AtanP1 = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35be2b4140133ad4
  have hBridge3 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge10 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (704928688366731444225 : Int) * (704928688366731444225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (496924455682440375786240805783354285850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P05AtanP1 * (q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (496924455682440375786240805783354285850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (496924455682440375786240805783354285850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (496924455682440375786240805783354285850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P05AtanP1 * (q11EdgeS005G012082P05AtanDown ^ 2)) = q11EdgeS005G012082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05AtanDown ^ 2) 1 q11EdgeS005G012082P05AtanP1 q11EdgeS005G012082P05AtanP2 q11EdgeS005G012082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_781a59ed0ccb7fda : q11EdgeS005G012082P05AtanP3 = N3.frac (350296304761574662044365066657462559552415294944843188868890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanP3_exact : (q11EdgeS005G012082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P05AtanP3 = N3.frac (350296304761574662044365066657462559552415294944843188868890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_781a59ed0ccb7fda
  have hBridge2 : q11EdgeS005G012082P05AtanP2 = N3.frac (496924455682440375786240805783354285850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fc3b84d35498704
  have hBridge3 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge10 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (496924455682440375786240805783354285850625 : Int) * (704928688366731444225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (350296304761574662044365066657462559552415294944843188868890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P05AtanP2 * (q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (350296304761574662044365066657462559552415294944843188868890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350296304761574662044365066657462559552415294944843188868890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (350296304761574662044365066657462559552415294944843188868890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P05AtanP2 * (q11EdgeS005G012082P05AtanDown ^ 2)) = q11EdgeS005G012082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05AtanDown ^ 2) 2 q11EdgeS005G012082P05AtanP2 q11EdgeS005G012082P05AtanP3 q11EdgeS005G012082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5552e1bca4356218 : q11EdgeS005G012082P05AtanP4 = N3.frac (246933914655289649080870684328573919432835618935123672197184956666792703079812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanP4_exact : (q11EdgeS005G012082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P05AtanP4 = N3.frac (246933914655289649080870684328573919432835618935123672197184956666792703079812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5552e1bca4356218
  have hBridge2 : q11EdgeS005G012082P05AtanP3 = N3.frac (350296304761574662044365066657462559552415294944843188868890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_781a59ed0ccb7fda
  have hBridge3 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge10 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (350296304761574662044365066657462559552415294944843188868890625 : Int) * (704928688366731444225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (246933914655289649080870684328573919432835618935123672197184956666792703079812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P05AtanP3 * (q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (246933914655289649080870684328573919432835618935123672197184956666792703079812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246933914655289649080870684328573919432835618935123672197184956666792703079812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (246933914655289649080870684328573919432835618935123672197184956666792703079812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P05AtanP3 * (q11EdgeS005G012082P05AtanDown ^ 2)) = q11EdgeS005G012082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05AtanDown ^ 2) 3 q11EdgeS005G012082P05AtanP3 q11EdgeS005G012082P05AtanP4 q11EdgeS005G012082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3e4fb62fd43468cb : q11EdgeS005G012082P05AtanP5 = N3.frac (174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanP5_exact : (q11EdgeS005G012082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P05AtanP5 = N3.frac (174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e4fb62fd43468cb
  have hBridge2 : q11EdgeS005G012082P05AtanP4 = N3.frac (246933914655289649080870684328573919432835618935123672197184956666792703079812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5552e1bca4356218
  have hBridge3 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge10 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246933914655289649080870684328573919432835618935123672197184956666792703079812890625 : Int) * (704928688366731444225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P05AtanP4 * (q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P05AtanP4 * (q11EdgeS005G012082P05AtanDown ^ 2)) = q11EdgeS005G012082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05AtanDown ^ 2) 4 q11EdgeS005G012082P05AtanP4 q11EdgeS005G012082P05AtanP5 q11EdgeS005G012082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6bb58a1a3a2afabd : q11EdgeS005G012082P05AtanP6 = N3.frac (122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanP6_exact : (q11EdgeS005G012082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P05AtanP6 = N3.frac (122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6bb58a1a3a2afabd
  have hBridge2 : q11EdgeS005G012082P05AtanP5 = N3.frac (174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e4fb62fd43468cb
  have hBridge3 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26550493185 : Int) * (26550493185 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (704928688366731444225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P05AtanDown ^ 2) = (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanDown) := pow_two q11EdgeS005G012082P05AtanDown
  have hBridge10 : (q11EdgeS005G012082P05AtanDown ^ 2) = N3.frac (704928688366731444225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174070800571215735736225843444524923821088504883877286778803329680318151487882990372920136821678212890625 : Int) * (704928688366731444225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P05AtanP5 * (q11EdgeS005G012082P05AtanDown ^ 2)) = N3.frac (122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P05AtanP5 * (q11EdgeS005G012082P05AtanDown ^ 2)) = q11EdgeS005G012082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P05AtanDown ^ 2) 5 q11EdgeS005G012082P05AtanP5 q11EdgeS005G012082P05AtanP6 q11EdgeS005G012082P05AtanP5_exact hBridge19
def q11EdgeS005G012082P05AtanSeries : QI := ⟨((82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Rat) / (1001 * 2 ^ 520)), ((82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G012082P05AtanShifted : QI := ⟨((82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Rat) / (1001 * 2 ^ 520)), ((82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G012082P05AtanPositive : QI := ⟨((82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Rat) / (1001 * 2 ^ 520)), ((82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G012082P05AtanValue : QI := ⟨((-26545334431 : Rat) / 1099511627776), ((-26545334429 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a760b6d5ca64071c : q11EdgeS005G012082P05AtanSeries.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_670748017274c421 : q11EdgeS005G012082P05AtanSeries.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanSeries_exact : atser q11EdgeS005G012082P05AtanRatio = q11EdgeS005G012082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P05AtanRatio q11EdgeS005G012082P05AtanDown q11EdgeS005G012082P05AtanUp q11EdgeS005G012082P05AtanH0 q11EdgeS005G012082P05AtanP6 q11EdgeS005G012082P05AtanSeries
    q11EdgeS005G012082P05AtanDown_exact q11EdgeS005G012082P05AtanUp_exact q11EdgeS005G012082P05AtanH0_exact q11EdgeS005G012082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P05AtanDown = N3.frac (26550493185) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P05AtanUp = N3.frac (13275246593) (549755813888) := by simp only [q11EdgeS005G012082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P05AtanH0 = N3.frac (198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e00c83d5859b13e7
  have hBridge7 : q11EdgeS005G012082P05AtanP6 = N3.frac (122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6bb58a1a3a2afabd
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26550493185 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (26550493185 : Int) * (198794607352251779719804225301767954883122038115137732012335423554735553594347578583422549863520012202682526828560465117177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (5278094867720711771854783293408794654575719144499274599129867999024094790183927639700412364126710764098439267280274292454038164938745 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanH0) = N3.frac (5278094867720711771854783293408794654575719144499274599129867999024094790183927639700412364126710764098439267280274292454038164938745) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26550493185 : Int) * (122707501129613995248376299621634402549679240461589101029591860699643177161840487553732884425758885678371621051595918212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3257944672490196182522637325419722283456805297811397681156455180837345507167193506852462269256503932656799826627799959885169918212890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanP6) = N3.frac (3257944672490196182522637325419722283456805297811397681156455180837345507167193506852462269256503932656799826627799959885169918212890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3257944672490196182522637325419722283456805297811397681156455180837345507167193506852462269256503932656799826627799959885169918212890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3257944672490196182522637325419722283456805297811397681156455180837345507167193506852462269256503932656799826627799959885169918212890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanP6) / (13 : Rat)) = N3.frac (3257944672490196182522637325419722283456805297811397681156455180837345507167193506852462269256503932656799826627799959885169918212890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((5278094867720711771854783293408794654575719144499274599129867999024094790183927639700412364126710764098439267280274292454038164938745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3257944672490196182522637325419722283456805297811397681156455180837345507167193506852462269256503932656799826627799959885169918212890625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanH0) - ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanP6) / (13 : Rat))) = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((5278094867720711771854783293408794654575719144499274599129867999024094790183927639700412364126710764098439267280274292454038164938745 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3257944672490196182522637325419722283456805297811397681156455180837345507167193506852462269256503932656799826627799959885169918212890625 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (82950727131519380050318262670805824417785513958156863360372919492626503697583135584799497624897675761760975245389699190072996113305996145728566000137764036685 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanH0) + ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanP6) / (13 : Rat))) = N3.frac (82950727131519380050318262670805824417785513958156863360372919492626503697583135584799497624897675761760975245389699190072996113305996145728566000137764036685) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((13275246593 : Int) * 1099511627776 - (26550493185 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082P05AtanUp - q11EdgeS005G012082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((82950727131519380050318262670805824417785513958156863360372919492626503697583135584799497624897675761760975245389699190072996113305996145728566000137764036685 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanH0) + ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P05AtanUp - q11EdgeS005G012082P05AtanDown)) = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082P05AtanSeries.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a760b6d5ca64071c
  have hBridge52 : q11EdgeS005G012082P05AtanSeries.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_670748017274c421
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanH0) - ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanP6) / (13 : Rat))) = q11EdgeS005G012082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanH0) + ((q11EdgeS005G012082P05AtanDown * q11EdgeS005G012082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P05AtanUp - q11EdgeS005G012082P05AtanDown)) = q11EdgeS005G012082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fee48a43229dfbf8 : q11EdgeS005G012082P05AtanShifted.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f56084c2b853ddeb : q11EdgeS005G012082P05AtanShifted.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanShifted_exact : atanS q11EdgeS005G012082P05AtanReduced = q11EdgeS005G012082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P05AtanReduced q11EdgeS005G012082P05AtanRatio q11EdgeS005G012082P05AtanIndex q11EdgeS005G012082P05AtanSeries q11EdgeS005G012082P05AtanShifted
    q11EdgeS005G012082P05AtanIndex_exact q11EdgeS005G012082P05AtanRatio_exact q11EdgeS005G012082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P05AtanSeries.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a760b6d5ca64071c
  have hBridge5 : q11EdgeS005G012082P05AtanSeries.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_670748017274c421
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G012082P05AtanSeries.lo) = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G012082P05AtanSeries.hi) = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G012082P05AtanShifted.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fee48a43229dfbf8
  have hBridge17 : q11EdgeS005G012082P05AtanShifted.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f56084c2b853ddeb
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G012082P05AtanSeries.lo) = q11EdgeS005G012082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G012082P05AtanSeries.hi) = q11EdgeS005G012082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G012082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5331c75506a1cee5 : q11EdgeS005G012082P05AtanPositive.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f110be8204530366 : q11EdgeS005G012082P05AtanPositive.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P05AtanPositive_exact : atanP q11EdgeS005G012082P05AtanMagnitude = q11EdgeS005G012082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P05AtanMagnitude q11EdgeS005G012082P05AtanReduced q11EdgeS005G012082P05AtanShifted q11EdgeS005G012082P05AtanPositive
    q11EdgeS005G012082P05AtanReduced_exact q11EdgeS005G012082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P05AtanMagnitude = N3.frac (10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (10795699674119914907 : Int) * 1 ≤ (1 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P05AtanShifted.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fee48a43229dfbf8
  have hBridge10 : q11EdgeS005G012082P05AtanShifted.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f56084c2b853ddeb
  have hBridge11 : q11EdgeS005G012082P05AtanPositive.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5331c75506a1cee5
  have hBridge12 : q11EdgeS005G012082P05AtanPositive.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f110be8204530366
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt15 : (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P05AtanShifted.lo = q11EdgeS005G012082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P05AtanShifted.hi = q11EdgeS005G012082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P05AtanValue_exact : atanI q11EdgeS005G012082P05AtanArgument = q11EdgeS005G012082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P05AtanArgument q11EdgeS005G012082P05AtanMagnitude q11EdgeS005G012082P05AtanPositive q11EdgeS005G012082P05AtanValue
    q11EdgeS005G012082P05AtanMagnitude_exact q11EdgeS005G012082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P05AtanArgument = N3.frac (-10795699674119914907) (447072573706250000000) := by simp only [q11EdgeS005G012082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-10795699674119914907 : Int) * 1 < (0 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P05AtanPositive.lo = N3.frac (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5331c75506a1cee5
  have hBridge10 : q11EdgeS005G012082P05AtanPositive.hi = N3.frac (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f110be8204530366
  have hBridge11 : (-q11EdgeS005G012082P05AtanPositive.hi) = N3.frac (-82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861) (((1001 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((1001 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (-26545334431 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) ≤ (-82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2485799642966956047366210542025783198139688657401008199677529951731734348715276616855668912592764729076015957843998864540144835177407181696302883924538944389120 rfl
  have hInt14 : (-82950727134644250349184570894418803244808473430211210101180555614636519814168132695358083010638102170927530708520685948125524142824339569383533573729360502861 : Int) * 1099511627776 < ((-26545334431 : Int)+1) * ((1001 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 950031585928414114982230807914454107103663710320716157724399009590630014575250237231672187558293275690120846007437304907434719816450998531890417235164141715455 rfl
  have hBridge15 : (rdn (-q11EdgeS005G012082P05AtanPositive.hi)) = N3.frac (-26545334431) 1099511627776 := root129_rdn_cert (-26545334431 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G012082P05AtanPositive.lo) = N3.frac (-82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435) (((1001 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((1001 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt18 : ((-26545334429 : Int)-1) * ((1001 * 2 ^ 520 : Nat) : Int) < (-82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2485799643518606847074502335081028307956361673426815756731451740188451253929195179852222378517723733467367539645644077646645981286612986234059924564538944389119 rfl
  have hInt19 : (-82950727131519380049816539191242334205677027810042226128720571476763548454685041486950546416793927961705696055924197584443848940005314951906249832732978880435 : Int) * 1099511627776 ≤ (-26545334429 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 950031585376763315273939014859208997286990694294908600670477221133913109361331674235118721633334271298769264205792091800933573707245193994133376595164141715456 rfl
  have hBridge20 : (rup (-q11EdgeS005G012082P05AtanPositive.lo)) = N3.frac (-26545334429) 1099511627776 := root129_rup_cert (-26545334429 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G012082P05AtanValue.lo = N3.frac (-26545334431) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G012082P05AtanValue.hi = N3.frac (-26545334429) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-26545334431 : Int) * 1099511627776 = (-26545334431 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G012082P05AtanPositive.hi)) = q11EdgeS005G012082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-26545334429 : Int) * 1099511627776 = (-26545334429 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G012082P05AtanPositive.lo)) = q11EdgeS005G012082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G012082P05 : EV := ⟨⟨((-1644795991 : Rat) / 549755813888), ((-1644795989 : Rat) / 549755813888)⟩, ⟨((122153729683 : Rat) / 1099511627776), ((122153729685 : Rat) / 1099511627776)⟩, ⟨((-26545334431 : Rat) / 1099511627776), ((-26545334429 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082P05AtU_exact : edge q11EdgeS005G012082P05U q11EdgeS005G012082Y = q11EdgeS005G012082P05 := by
  refine q11Edge082_exact q11EdgeS005G012082P05U q11EdgeS005G012082Y q11EdgeS005G012082P05LogArgument q11EdgeS005G012082P05AtanArgument q11EdgeS005G012082P05LogValue q11EdgeS005G012082P05AtanValue q11EdgeS005G012082P05
    q11EdgeS005G012082P05LogArgument_exact q11EdgeS005G012082P05AtanArgument_exact q11EdgeS005G012082P05LogValue_exact q11EdgeS005G012082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P05U = N3.frac (-10795699674119914907) (400179915796059222500) := by simp only [q11EdgeS005G012082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (400179915796059222500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-10795699674119914907 : Int) * 1 < (0 : Int) * 400179915796059222500 := by decide +kernel
  have hBridge19 : q11EdgeS005G012082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P05LogValue.lo = N3.frac (122153729683) (549755813888) := by simp only [q11EdgeS005G012082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P05LogValue.hi = N3.frac (122153729685) (549755813888) := by simp only [q11EdgeS005G012082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (122153729683 : Int) * (1099511627776 : Int) = (122153729683 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.lo) = N3.frac (122153729683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (122153729685 : Int) * (1099511627776 : Int) = (122153729685 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.hi) = N3.frac (122153729685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P05AtanValue.lo = N3.frac (-26545334431) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P05AtanValue.hi = N3.frac (-26545334429) (1099511627776) := by simp only [q11EdgeS005G012082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((122153729685 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-977357898091 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.hi) - (1 : Rat)) = N3.frac (-977357898091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-10795699674119914907 : Int) * (-977357898091 : Int) * (440002470620187690577071964160000 : Int) = (10551262341919533703789297742537 : Int) * 400179915796059222500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.hi) - (1 : Rat))) = N3.frac (10551262341919533703789297742537) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (-26545334431 : Int) * (5500030882752346132213399552 : Int) = (-148346137299503792561171875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P05AtanValue.lo) = N3.frac (-148346137299503792561171875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10551262341919533703789297742537 : Int) * 5500030882752346132213399552 + (-148346137299503792561171875 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (-1316428642040769701104452257463 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P05AtanValue.lo)) = N3.frac (-1316428642040769701104452257463) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((122153729683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-977357898093 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.lo) - (1 : Rat)) = N3.frac (-977357898093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-10795699674119914907 : Int) * (-977357898093 : Int) * (440002470620187690577071964160000 : Int) = (10551262341941125103137537572351 : Int) * 400179915796059222500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.lo) - (1 : Rat))) = N3.frac (10551262341941125103137537572351) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (-26545334429 : Int) * (5500030882752346132213399552 : Int) = (-148346137288326978218515625 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P05AtanValue.hi) = N3.frac (-148346137288326978218515625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((10551262341941125103137537572351 : Int) * 5500030882752346132213399552 + (-148346137288326978218515625 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (-1316428641125033154343712427649 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P05AtanValue.hi)) = N3.frac (-1316428641125033154343712427649) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt79 : (-3289591982 : Int) * 440002470620187690577071964160000 ≤ (-1316428642040769701104452257463 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1316428642040769701104452257463 : Int) * 1099511627776 < ((-3289591982 : Int)+1) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P05AtanValue.lo))) = N3.frac (-3289591982) 1099511627776 := root129_rdn_cert (-3289591982 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt83 : ((-3289591978 : Int)-1) * 440002470620187690577071964160000 < (-1316428641125033154343712427649 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1316428641125033154343712427649 : Int) * 1099511627776 ≤ (-3289591978 : Int) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P05AtanValue.hi))) = N3.frac (-3289591978) 1099511627776 := root129_rup_cert (-3289591978 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P05.g.lo = N3.frac (-1644795991) (549755813888) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-3289591982 : Int) * 549755813888 = (-1644795991 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P05AtanValue.lo))) = q11EdgeS005G012082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P05.g.hi = N3.frac (-1644795989) (549755813888) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-3289591978 : Int) * 549755813888 = (-1644795989 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P05AtanValue.hi))) = q11EdgeS005G012082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P05.l.lo = N3.frac (122153729683) (1099511627776) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (122153729683 : Int) * 1099511627776 = (122153729683 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.lo) = q11EdgeS005G012082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P05.l.hi = N3.frac (122153729685) (1099511627776) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (122153729685 : Int) * 1099511627776 = (122153729685 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P05LogValue.hi) = q11EdgeS005G012082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P05.a.lo = N3.frac (-26545334431) (1099511627776) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-26545334431 : Int) * 1099511627776 = (-26545334431 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P05AtanValue.lo = q11EdgeS005G012082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P05.a.hi = N3.frac (-26545334429) (1099511627776) := by simp only [q11EdgeS005G012082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-26545334429 : Int) * 1099511627776 = (-26545334429 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P05AtanValue.hi = q11EdgeS005G012082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P05_exact : edge (q11EdgeS005G012082X - pinnedEdge 5) q11EdgeS005G012082Y = q11EdgeS005G012082P05 := by
  rw [q11EdgeS005G012082P05U_exact]
  exact q11EdgeS005G012082P05AtU_exact

end Li2Lean.P0.Q11Data
end
