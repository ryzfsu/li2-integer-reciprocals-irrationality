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

def q11EdgeS005G012082P00U : Rat := ((478633495396834198311 : Rat) / 800359831592118445000)
def q11EdgeS005G012082P00LogArgument : Rat := ((1028585567557112659148867684839134075252721 : Rat) / 640575860026164198494969842909218025000000)
def q11EdgeS005G012082P00AtanArgument : Rat := ((478633495396834198311 : Rat) / 894145147412500000000)
theorem q11EdgeS005G012082P00U_exact : q11EdgeS005G012082X - pinnedEdge 0 = q11EdgeS005G012082P00U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (8 : Int) * 800359831592118445000) * (800359831592118445000 : Int) = (478633495396834198311 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 0) = N3.frac (478633495396834198311) (800359831592118445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P00U = N3.frac (478633495396834198311) (800359831592118445000) := by simp only [q11EdgeS005G012082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (478633495396834198311 : Int) * 800359831592118445000 = (478633495396834198311 : Int) * 800359831592118445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 0) = q11EdgeS005G012082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P00LogArgument_exact : q11EdgeS005G012082P00U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P00LogArgument := by
  have hBridge1 : q11EdgeS005G012082P00U = N3.frac (478633495396834198311) (800359831592118445000) := by simp only [q11EdgeS005G012082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (478633495396834198311 : Int) * (478633495396834198311 : Int) * (640575860026164198494969842909218025000000 : Int) = (229090022915791303703711434839134075252721 : Int) * 800359831592118445000 * 800359831592118445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P00U * q11EdgeS005G012082P00U) = N3.frac (229090022915791303703711434839134075252721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00U ^ 2) = (q11EdgeS005G012082P00U * q11EdgeS005G012082P00U) := pow_two q11EdgeS005G012082P00U
  have hBridge8 : (q11EdgeS005G012082P00U ^ 2) = N3.frac (229090022915791303703711434839134075252721) (640575860026164198494969842909218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((229090022915791303703711434839134075252721 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 640575860026164198494969842909218025000000) * (640575860026164198494969842909218025000000 : Int) = (1028585567557112659148867684839134075252721 : Int) * 640575860026164198494969842909218025000000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P00U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (1028585567557112659148867684839134075252721) (640575860026164198494969842909218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P00LogArgument = N3.frac (1028585567557112659148867684839134075252721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1028585567557112659148867684839134075252721 : Int) * 640575860026164198494969842909218025000000 = (1028585567557112659148867684839134075252721 : Int) * 640575860026164198494969842909218025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P00U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P00AtanArgument_exact : q11EdgeS005G012082P00U / q11EdgeS005G012082Y = q11EdgeS005G012082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P00U = N3.frac (478633495396834198311) (800359831592118445000) := by simp only [q11EdgeS005G012082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (478633495396834198311 : Int) * 160071966318423689 * (894145147412500000000 : Int) = (478633495396834198311 : Int) * 800359831592118445000 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P00U / q11EdgeS005G012082Y) = N3.frac (478633495396834198311) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P00AtanArgument = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (478633495396834198311 : Int) * 894145147412500000000 = (478633495396834198311 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P00U / q11EdgeS005G012082Y) = q11EdgeS005G012082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P00LogK : Int := 1
def q11EdgeS005G012082P00LogDown : Rat := ((882753989235 : Rat) / 1099511627776)
def q11EdgeS005G012082P00LogUp : Rat := ((220688497309 : Rat) / 274877906944)
def q11EdgeS005G012082P00LogY : Rat := ((-216757638541 : Rat) / 1982265617011)
theorem q11EdgeS005G012082P00LogK_exact : logRed q11EdgeS005G012082P00LogArgument = q11EdgeS005G012082P00LogK := by
  have hBridge1 : q11EdgeS005G012082P00LogArgument = N3.frac (1028585567557112659148867684839134075252721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (640575860026164198494969842909218025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (43027813664450477415679851109637051857681 : Int) * 1028585567557112659148867684839134075252721 + (-69090627512848799596668447686466417925224 : Int) * 640575860026164198494969842909218025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P00LogArgument.num = (1028585567557112659148867684839134075252721 : Int) ∧ q11EdgeS005G012082P00LogArgument.den = (640575860026164198494969842909218025000000 : Nat) := N3.canonical hInt2 (43027813664450477415679851109637051857681) (-69090627512848799596668447686466417925224) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1028585567557112659148867684839134075252721 := by decide +kernel
  have hInt6 : (1028585567557112659148867684839134075252721 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1028585567557112659148867684839134075252721 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 640575860026164198494969842909218025000000 := by decide +kernel
  have hInt9 : (640575860026164198494969842909218025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 640575860026164198494969842909218025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1028585567557112659148867684839134075252721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (1028585567557112659148867684839134075252721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P00LogArgument / pow2z (1 : Int)) = N3.frac (1028585567557112659148867684839134075252721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1028585567557112659148867684839134075252721 : Int) * 3 ≤ (4 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1281151720052328396989939685818436050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1281151720052328396989939685818436050000000 ≤ (1028585567557112659148867684839134075252721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1028585567557112659148867684839134075252721 : Int) - (Nat.log2 640575860026164198494969842909218025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082P00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G012082P00LogDown_exact : rdn (q11EdgeS005G012082P00LogArgument / pow2z q11EdgeS005G012082P00LogK) = q11EdgeS005G012082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogArgument = N3.frac (1028585567557112659148867684839134075252721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1028585567557112659148867684839134075252721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (1028585567557112659148867684839134075252721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P00LogArgument / pow2z q11EdgeS005G012082P00LogK) = N3.frac (1028585567557112659148867684839134075252721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : (882753989235 : Int) * 1281151720052328396989939685818436050000000 ≤ (1028585567557112659148867684839134075252721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1028585567557112659148867684839134075252721 : Int) * 1099511627776 < ((882753989235 : Int)+1) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P00LogArgument / pow2z q11EdgeS005G012082P00LogK)) = N3.frac (882753989235) 1099511627776 := root129_rdn_cert (882753989235 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P00LogDown = N3.frac (882753989235) (1099511627776) := by simp only [q11EdgeS005G012082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (882753989235 : Int) * 1099511627776 = (882753989235 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P00LogArgument / pow2z q11EdgeS005G012082P00LogK)) = q11EdgeS005G012082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P00LogUp_exact : rup (q11EdgeS005G012082P00LogArgument / pow2z q11EdgeS005G012082P00LogK) = q11EdgeS005G012082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogArgument = N3.frac (1028585567557112659148867684839134075252721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (640575860026164198494969842909218025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281151720052328396989939685818436050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1028585567557112659148867684839134075252721 : Int) * 1 * (1281151720052328396989939685818436050000000 : Int) = (1028585567557112659148867684839134075252721 : Int) * 640575860026164198494969842909218025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P00LogArgument / pow2z q11EdgeS005G012082P00LogK) = N3.frac (1028585567557112659148867684839134075252721) (1281151720052328396989939685818436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1281151720052328396989939685818436050000000 : Nat) := by decide +kernel
  have hInt17 : ((882753989236 : Int)-1) * 1281151720052328396989939685818436050000000 < (1028585567557112659148867684839134075252721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1028585567557112659148867684839134075252721 : Int) * 1099511627776 ≤ (882753989236 : Int) * 1281151720052328396989939685818436050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P00LogArgument / pow2z q11EdgeS005G012082P00LogK)) = N3.frac (882753989236) 1099511627776 := root129_rup_cert (882753989236 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P00LogUp = N3.frac (220688497309) (274877906944) := by simp only [q11EdgeS005G012082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (882753989236 : Int) * 274877906944 = (220688497309 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P00LogArgument / pow2z q11EdgeS005G012082P00LogK)) = q11EdgeS005G012082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P00LogY_exact : logCoordinate q11EdgeS005G012082P00LogDown = q11EdgeS005G012082P00LogY := by
  have hBridge1 : q11EdgeS005G012082P00LogDown = N3.frac (882753989235) (1099511627776) := by simp only [q11EdgeS005G012082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((882753989235 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-216757638541 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P00LogDown - (1 : Rat)) = N3.frac (-216757638541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((882753989235 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1982265617011 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P00LogDown + (1 : Rat)) = N3.frac (1982265617011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-216757638541 : Int) * 1099511627776 * (1982265617011 : Int) = (-216757638541 : Int) * 1099511627776 * (1982265617011 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P00LogDown - (1 : Rat)) / (q11EdgeS005G012082P00LogDown + (1 : Rat))) = N3.frac (-216757638541) (1982265617011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P00LogDown = ((q11EdgeS005G012082P00LogDown - (1 : Rat)) / (q11EdgeS005G012082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P00LogDown = N3.frac (-216757638541) (1982265617011) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-216757638541 : Int) * 1982265617011 = (-216757638541 : Int) * 1982265617011 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P00LogDown = q11EdgeS005G012082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P00LogH0 : Rat := ((3258830102442957167612912725100579512004092798451661258752704561598403029480803420574220560118729787823326234754672678983185868 : Rat) / 3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465)
def q11EdgeS005G012082P00LogH1 : Rat := ((277337151210326604693547029506354769589708673019397363950349915637707633825133592219845957394306026563 : Rat) / 826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665)
def q11EdgeS005G012082P00LogH2 : Rat := ((42406489223071017328425052172423910572542779337610230776300028256429165212768 : Rat) / 210220143084586962722719876392574064189553023397476411101736019865690192388865)
def q11EdgeS005G012082P00LogH3 : Rat := ((1542914946470248301190532371328534673952616586525279 : Rat) / 10699922371817912503405513143630526590293690733390213)
def q11EdgeS005G012082P00LogH4 : Rat := ((43646001605016843135793460 : Rat) / 389008320662016052724837979)
def q11EdgeS005G012082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P00LogP1 : Rat := ((46983873865870808608681 : Rat) / 3929376976384000532574121)
def q11EdgeS005G012082P00LogP2 : Rat := ((2207484403444057961887406803677082938988559761 : Rat) / 15440003422536670279084434550693400563194358922641)
def q11EdgeS005G012082P00LogP3 : Rat := ((103716168772292687287115025994314776240067076397743816399852431885241 : Rat) / 60669593963805761247538203865100740025845028397540089784050799384037573561)
def q11EdgeS005G012082P00LogP4 : Rat := ((4872987391448768458986025395982084906133528875524486687558419690436293905710166037068377121 : Rat) / 238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881)
def q11EdgeS005G012082P00LogP5 : Rat := ((228951824949807756257057400581169492216595376979689517010416672240730633487490548151725014121292855617800622387401 : Rat) / 936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601)
def q11EdgeS005G012082P00LogP6 : Rat := ((10757043664802700796119767379855075643677859138080833613006608943954736824155837607386494336694309034709469200345626123853293525393628081 : Rat) / 3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721)
theorem q11EdgeS005G012082P00LogH6_exact : hsum (q11EdgeS005G012082P00LogY ^ 2) 6 0 = q11EdgeS005G012082P00LogH6 := by
  have hBridge1 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge8 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P00LogH5_exact : hsum (q11EdgeS005G012082P00LogY ^ 2) 5 1 = q11EdgeS005G012082P00LogH5 := by
  have hBridge1 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge8 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (46983873865870808608681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3929376976384000532574121 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH6)) = q11EdgeS005G012082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 5 0 q11EdgeS005G012082P00LogH6 q11EdgeS005G012082P00LogH5 q11EdgeS005G012082P00LogH6_exact hBridge32
theorem q11EdgeS005G012082P00LogH4_exact : hsum (q11EdgeS005G012082P00LogY ^ 2) 4 2 = q11EdgeS005G012082P00LogH4 := by
  have hBridge1 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge8 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogH4 = N3.frac (43646001605016843135793460) (389008320662016052724837979) := by simp only [q11EdgeS005G012082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43223146740224005858315331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (46983873865870808608681 : Int) * (1 : Int) * (43223146740224005858315331 : Int) = (46983873865870808608681 : Int) * 3929376976384000532574121 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH5) = N3.frac (46983873865870808608681) (43223146740224005858315331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43223146740224005858315331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (389008320662016052724837979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43223146740224005858315331 + (46983873865870808608681 : Int) * 9) * (389008320662016052724837979 : Int) = (43646001605016843135793460 : Int) * 9 * 43223146740224005858315331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH5)) = N3.frac (43646001605016843135793460) (389008320662016052724837979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (389008320662016052724837979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (389008320662016052724837979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43646001605016843135793460 : Int) * 389008320662016052724837979 = (43646001605016843135793460 : Int) * 389008320662016052724837979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH5)) = q11EdgeS005G012082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 4 1 q11EdgeS005G012082P00LogH5 q11EdgeS005G012082P00LogH4 q11EdgeS005G012082P00LogH5_exact hBridge32
theorem q11EdgeS005G012082P00LogH3_exact : hsum (q11EdgeS005G012082P00LogY ^ 2) 3 3 = q11EdgeS005G012082P00LogH3 := by
  have hBridge1 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge8 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogH3 = N3.frac (1542914946470248301190532371328534673952616586525279) (10699922371817912503405513143630526590293690733390213) := by simp only [q11EdgeS005G012082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P00LogH4 = N3.frac (43646001605016843135793460) (389008320662016052724837979) := by simp only [q11EdgeS005G012082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (389008320662016052724837979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1528560338831130357629359020518646655756241533341459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (46983873865870808608681 : Int) * (43646001605016843135793460 : Int) * (1528560338831130357629359020518646655756241533341459 : Int) = (2050658234159706223024764401412574028053579026260 : Int) * 3929376976384000532574121 * 389008320662016052724837979 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH4) = N3.frac (2050658234159706223024764401412574028053579026260) (1528560338831130357629359020518646655756241533341459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1528560338831130357629359020518646655756241533341459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10699922371817912503405513143630526590293690733390213 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1528560338831130357629359020518646655756241533341459 + (2050658234159706223024764401412574028053579026260 : Int) * 7) * (10699922371817912503405513143630526590293690733390213 : Int) = (1542914946470248301190532371328534673952616586525279 : Int) * 7 * 1528560338831130357629359020518646655756241533341459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH4)) = N3.frac (1542914946470248301190532371328534673952616586525279) (10699922371817912503405513143630526590293690733390213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10699922371817912503405513143630526590293690733390213 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10699922371817912503405513143630526590293690733390213 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1542914946470248301190532371328534673952616586525279 : Int) * 10699922371817912503405513143630526590293690733390213 = (1542914946470248301190532371328534673952616586525279 : Int) * 10699922371817912503405513143630526590293690733390213 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH4)) = q11EdgeS005G012082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 3 2 q11EdgeS005G012082P00LogH4 q11EdgeS005G012082P00LogH3 q11EdgeS005G012082P00LogH4_exact hBridge32
theorem q11EdgeS005G012082P00LogH2_exact : hsum (q11EdgeS005G012082P00LogY ^ 2) 2 4 = q11EdgeS005G012082P00LogH2 := by
  have hBridge1 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge8 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogH2 = N3.frac (42406489223071017328425052172423910572542779337610230776300028256429165212768) (210220143084586962722719876392574064189553023397476411101736019865690192388865) := by simp only [q11EdgeS005G012082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P00LogH3 = N3.frac (1542914946470248301190532371328534673952616586525279) (10699922371817912503405513143630526590293690733390213) := by simp only [q11EdgeS005G012082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10699922371817912503405513143630526590293690733390213 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42044028616917392544543975278514812837910604679495282220347203973138038477773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (46983873865870808608681 : Int) * (1542914946470248301190532371328534673952616586525279 : Int) * (42044028616917392544543975278514812837910604679495282220347203973138038477773 : Int) = (72492121230724956776215378781819546926434931622989711190564856658225346999 : Int) * 3929376976384000532574121 * 10699922371817912503405513143630526590293690733390213 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH3) = N3.frac (72492121230724956776215378781819546926434931622989711190564856658225346999) (42044028616917392544543975278514812837910604679495282220347203973138038477773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42044028616917392544543975278514812837910604679495282220347203973138038477773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (210220143084586962722719876392574064189553023397476411101736019865690192388865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42044028616917392544543975278514812837910604679495282220347203973138038477773 + (72492121230724956776215378781819546926434931622989711190564856658225346999 : Int) * 5) * (210220143084586962722719876392574064189553023397476411101736019865690192388865 : Int) = (42406489223071017328425052172423910572542779337610230776300028256429165212768 : Int) * 5 * 42044028616917392544543975278514812837910604679495282220347203973138038477773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH3)) = N3.frac (42406489223071017328425052172423910572542779337610230776300028256429165212768) (210220143084586962722719876392574064189553023397476411101736019865690192388865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (210220143084586962722719876392574064189553023397476411101736019865690192388865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (210220143084586962722719876392574064189553023397476411101736019865690192388865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42406489223071017328425052172423910572542779337610230776300028256429165212768 : Int) * 210220143084586962722719876392574064189553023397476411101736019865690192388865 = (42406489223071017328425052172423910572542779337610230776300028256429165212768 : Int) * 210220143084586962722719876392574064189553023397476411101736019865690192388865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH3)) = q11EdgeS005G012082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 2 3 q11EdgeS005G012082P00LogH3 q11EdgeS005G012082P00LogH2 q11EdgeS005G012082P00LogH3_exact hBridge32
theorem q11EdgeS005G012082P00LogH1_exact : hsum (q11EdgeS005G012082P00LogY ^ 2) 1 5 = q11EdgeS005G012082P00LogH1 := by
  have hBridge1 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge8 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogH1 = N3.frac (277337151210326604693547029506354769589708673019397363950349915637707633825133592219845957394306026563) (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665) := by simp only [q11EdgeS005G012082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P00LogH2 = N3.frac (42406489223071017328425052172423910572542779337610230776300028256429165212768) (210220143084586962722719876392574064189553023397476411101736019865690192388865) := by simp only [q11EdgeS005G012082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (210220143084586962722719876392574064189553023397476411101736019865690192388865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (46983873865870808608681 : Int) * (42406489223071017328425052172423910572542779337610230776300028256429165212768 : Int) * (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 : Int) = (1992421140751178461975340223621030306965643178795820477122558718833784927818939667160480787416839008 : Int) * 3929376976384000532574121 * 210220143084586962722719876392574064189553023397476411101736019865690192388865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH2) = N3.frac (1992421140751178461975340223621030306965643178795820477122558718833784927818939667160480787416839008) (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 + (1992421140751178461975340223621030306965643178795820477122558718833784927818939667160480787416839008 : Int) * 3) * (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 : Int) = (277337151210326604693547029506354769589708673019397363950349915637707633825133592219845957394306026563 : Int) * 3 * 826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH2)) = N3.frac (277337151210326604693547029506354769589708673019397363950349915637707633825133592219845957394306026563) (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (277337151210326604693547029506354769589708673019397363950349915637707633825133592219845957394306026563 : Int) * 826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 = (277337151210326604693547029506354769589708673019397363950349915637707633825133592219845957394306026563 : Int) * 826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH2)) = q11EdgeS005G012082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 1 4 q11EdgeS005G012082P00LogH2 q11EdgeS005G012082P00LogH1 q11EdgeS005G012082P00LogH2_exact hBridge32
theorem q11EdgeS005G012082P00LogH0_exact : hsum (q11EdgeS005G012082P00LogY ^ 2) 0 6 = q11EdgeS005G012082P00LogH0 := by
  have hBridge1 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge8 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P00LogH0 = N3.frac (3258830102442957167612912725100579512004092798451661258752704561598403029480803420574220560118729787823326234754672678983185868) (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465) := by simp only [q11EdgeS005G012082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P00LogH1 = N3.frac (277337151210326604693547029506354769589708673019397363950349915637707633825133592219845957394306026563) (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665) := by simp only [q11EdgeS005G012082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (46983873865870808608681 : Int) * (277337151210326604693547029506354769589708673019397363950349915637707633825133592219845957394306026563 : Int) * (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 : Int) = (13030373730785924859156347239604792083487279346394296984924878740762129701387262073103105009434158085680009511097859458393403 : Int) * 3929376976384000532574121 * 826034190208726278694715067848201217848229089521804630419682070756621546691943957658056429820667562665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH1) = N3.frac (13030373730785924859156347239604792083487279346394296984924878740762129701387262073103105009434158085680009511097859458393403) (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 + (13030373730785924859156347239604792083487279346394296984924878740762129701387262073103105009434158085680009511097859458393403 : Int) * 1) * (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 : Int) = (3258830102442957167612912725100579512004092798451661258752704561598403029480803420574220560118729787823326234754672678983185868 : Int) * 1 * 3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH1)) = N3.frac (3258830102442957167612912725100579512004092798451661258752704561598403029480803420574220560118729787823326234754672678983185868) (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3258830102442957167612912725100579512004092798451661258752704561598403029480803420574220560118729787823326234754672678983185868 : Int) * 3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 = (3258830102442957167612912725100579512004092798451661258752704561598403029480803420574220560118729787823326234754672678983185868 : Int) * 3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P00LogY ^ 2) * q11EdgeS005G012082P00LogH1)) = q11EdgeS005G012082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 0 5 q11EdgeS005G012082P00LogH1 q11EdgeS005G012082P00LogH0 q11EdgeS005G012082P00LogH1_exact hBridge32
theorem q11EdgeS005G012082P00LogP0_exact : (q11EdgeS005G012082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P00LogP0 := by
  have hBridge1 : q11EdgeS005G012082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P00LogP1_exact : (q11EdgeS005G012082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P00LogP1 := by
  have hBridge1 : q11EdgeS005G012082P00LogP1 = N3.frac (46983873865870808608681) (3929376976384000532574121) := by simp only [q11EdgeS005G012082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge10 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (46983873865870808608681 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1 * 3929376976384000532574121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P00LogP0 * (q11EdgeS005G012082P00LogY ^ 2)) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (46983873865870808608681 : Int) * 3929376976384000532574121 = (46983873865870808608681 : Int) * 3929376976384000532574121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P00LogP0 * (q11EdgeS005G012082P00LogY ^ 2)) = q11EdgeS005G012082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 0 q11EdgeS005G012082P00LogP0 q11EdgeS005G012082P00LogP1 q11EdgeS005G012082P00LogP0_exact hBridge19
theorem q11EdgeS005G012082P00LogP2_exact : (q11EdgeS005G012082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P00LogP2 := by
  have hBridge1 : q11EdgeS005G012082P00LogP2 = N3.frac (2207484403444057961887406803677082938988559761) (15440003422536670279084434550693400563194358922641) := by simp only [q11EdgeS005G012082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P00LogP1 = N3.frac (46983873865870808608681) (3929376976384000532574121) := by simp only [q11EdgeS005G012082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge10 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge9.trans hBridge8
  have hInt11 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15440003422536670279084434550693400563194358922641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (46983873865870808608681 : Int) * (46983873865870808608681 : Int) * (15440003422536670279084434550693400563194358922641 : Int) = (2207484403444057961887406803677082938988559761 : Int) * 3929376976384000532574121 * 3929376976384000532574121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P00LogP1 * (q11EdgeS005G012082P00LogY ^ 2)) = N3.frac (2207484403444057961887406803677082938988559761) (15440003422536670279084434550693400563194358922641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15440003422536670279084434550693400563194358922641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15440003422536670279084434550693400563194358922641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2207484403444057961887406803677082938988559761 : Int) * 15440003422536670279084434550693400563194358922641 = (2207484403444057961887406803677082938988559761 : Int) * 15440003422536670279084434550693400563194358922641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P00LogP1 * (q11EdgeS005G012082P00LogY ^ 2)) = q11EdgeS005G012082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 1 q11EdgeS005G012082P00LogP1 q11EdgeS005G012082P00LogP2 q11EdgeS005G012082P00LogP1_exact hBridge19
theorem q11EdgeS005G012082P00LogP3_exact : (q11EdgeS005G012082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P00LogP3 := by
  have hBridge1 : q11EdgeS005G012082P00LogP3 = N3.frac (103716168772292687287115025994314776240067076397743816399852431885241) (60669593963805761247538203865100740025845028397540089784050799384037573561) := by simp only [q11EdgeS005G012082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P00LogP2 = N3.frac (2207484403444057961887406803677082938988559761) (15440003422536670279084434550693400563194358922641) := by simp only [q11EdgeS005G012082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge10 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge9.trans hBridge8
  have hInt11 : (15440003422536670279084434550693400563194358922641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (60669593963805761247538203865100740025845028397540089784050799384037573561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2207484403444057961887406803677082938988559761 : Int) * (46983873865870808608681 : Int) * (60669593963805761247538203865100740025845028397540089784050799384037573561 : Int) = (103716168772292687287115025994314776240067076397743816399852431885241 : Int) * 15440003422536670279084434550693400563194358922641 * 3929376976384000532574121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P00LogP2 * (q11EdgeS005G012082P00LogY ^ 2)) = N3.frac (103716168772292687287115025994314776240067076397743816399852431885241) (60669593963805761247538203865100740025845028397540089784050799384037573561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60669593963805761247538203865100740025845028397540089784050799384037573561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (60669593963805761247538203865100740025845028397540089784050799384037573561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (103716168772292687287115025994314776240067076397743816399852431885241 : Int) * 60669593963805761247538203865100740025845028397540089784050799384037573561 = (103716168772292687287115025994314776240067076397743816399852431885241 : Int) * 60669593963805761247538203865100740025845028397540089784050799384037573561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P00LogP2 * (q11EdgeS005G012082P00LogY ^ 2)) = q11EdgeS005G012082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 2 q11EdgeS005G012082P00LogP2 q11EdgeS005G012082P00LogP3 q11EdgeS005G012082P00LogP2_exact hBridge19
theorem q11EdgeS005G012082P00LogP4_exact : (q11EdgeS005G012082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P00LogP4 := by
  have hBridge1 : q11EdgeS005G012082P00LogP4 = N3.frac (4872987391448768458986025395982084906133528875524486687558419690436293905710166037068377121) (238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881) := by simp only [q11EdgeS005G012082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P00LogP3 = N3.frac (103716168772292687287115025994314776240067076397743816399852431885241) (60669593963805761247538203865100740025845028397540089784050799384037573561) := by simp only [q11EdgeS005G012082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge10 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge9.trans hBridge8
  have hInt11 : (60669593963805761247538203865100740025845028397540089784050799384037573561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (103716168772292687287115025994314776240067076397743816399852431885241 : Int) * (46983873865870808608681 : Int) * (238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881 : Int) = (4872987391448768458986025395982084906133528875524486687558419690436293905710166037068377121 : Int) * 60669593963805761247538203865100740025845028397540089784050799384037573561 * 3929376976384000532574121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P00LogP3 * (q11EdgeS005G012082P00LogY ^ 2)) = N3.frac (4872987391448768458986025395982084906133528875524486687558419690436293905710166037068377121) (238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4872987391448768458986025395982084906133528875524486687558419690436293905710166037068377121 : Int) * 238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881 = (4872987391448768458986025395982084906133528875524486687558419690436293905710166037068377121 : Int) * 238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P00LogP3 * (q11EdgeS005G012082P00LogY ^ 2)) = q11EdgeS005G012082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 3 q11EdgeS005G012082P00LogP3 q11EdgeS005G012082P00LogP4 q11EdgeS005G012082P00LogP3_exact hBridge19
theorem q11EdgeS005G012082P00LogP5_exact : (q11EdgeS005G012082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P00LogP5 := by
  have hBridge1 : q11EdgeS005G012082P00LogP5 = N3.frac (228951824949807756257057400581169492216595376979689517010416672240730633487490548151725014121292855617800622387401) (936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601) := by simp only [q11EdgeS005G012082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P00LogP4 = N3.frac (4872987391448768458986025395982084906133528875524486687558419690436293905710166037068377121) (238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881) := by simp only [q11EdgeS005G012082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge10 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge9.trans hBridge8
  have hInt11 : (238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4872987391448768458986025395982084906133528875524486687558419690436293905710166037068377121 : Int) * (46983873865870808608681 : Int) * (936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601 : Int) = (228951824949807756257057400581169492216595376979689517010416672240730633487490548151725014121292855617800622387401 : Int) * 238393705687944091975386743967734839205838121074113890453010698631059609434904461084576170222414881 * 3929376976384000532574121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P00LogP4 * (q11EdgeS005G012082P00LogY ^ 2)) = N3.frac (228951824949807756257057400581169492216595376979689517010416672240730633487490548151725014121292855617800622387401) (936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (228951824949807756257057400581169492216595376979689517010416672240730633487490548151725014121292855617800622387401 : Int) * 936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601 = (228951824949807756257057400581169492216595376979689517010416672240730633487490548151725014121292855617800622387401 : Int) * 936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P00LogP4 * (q11EdgeS005G012082P00LogY ^ 2)) = q11EdgeS005G012082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 4 q11EdgeS005G012082P00LogP4 q11EdgeS005G012082P00LogP5 q11EdgeS005G012082P00LogP4_exact hBridge19
theorem q11EdgeS005G012082P00LogP6_exact : (q11EdgeS005G012082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P00LogP6 := by
  have hBridge1 : q11EdgeS005G012082P00LogP6 = N3.frac (10757043664802700796119767379855075643677859138080833613006608943954736824155837607386494336694309034709469200345626123853293525393628081) (3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721) := by simp only [q11EdgeS005G012082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P00LogP5 = N3.frac (228951824949807756257057400581169492216595376979689517010416672240730633487490548151725014121292855617800622387401) (936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601) := by simp only [q11EdgeS005G012082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge10 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge9.trans hBridge8
  have hInt11 : (936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (228951824949807756257057400581169492216595376979689517010416672240730633487490548151725014121292855617800622387401 : Int) * (46983873865870808608681 : Int) * (3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721 : Int) = (10757043664802700796119767379855075643677859138080833613006608943954736824155837607386494336694309034709469200345626123853293525393628081 : Int) * 936738738445071065729799820450497754666841419655199700365881582354297517973857477200899698444241162983447684052979745894601 * 3929376976384000532574121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P00LogP5 * (q11EdgeS005G012082P00LogY ^ 2)) = N3.frac (10757043664802700796119767379855075643677859138080833613006608943954736824155837607386494336694309034709469200345626123853293525393628081) (3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10757043664802700796119767379855075643677859138080833613006608943954736824155837607386494336694309034709469200345626123853293525393628081 : Int) * 3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721 = (10757043664802700796119767379855075643677859138080833613006608943954736824155837607386494336694309034709469200345626123853293525393628081 : Int) * 3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P00LogP5 * (q11EdgeS005G012082P00LogY ^ 2)) = q11EdgeS005G012082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00LogY ^ 2) 5 q11EdgeS005G012082P00LogP5 q11EdgeS005G012082P00LogP6 q11EdgeS005G012082P00LogP5_exact hBridge19
def q11EdgeS005G012082P00LogPositive : QI := ⟨((130174576081 : Rat) / 274877906944), ((65087288041 : Rat) / 137438953472)⟩
theorem q11EdgeS005G012082P00LogPositive_exact : logPos q11EdgeS005G012082P00LogArgument q11EdgeS005G012082P00LogK = q11EdgeS005G012082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P00LogArgument q11EdgeS005G012082P00LogK q11EdgeS005G012082P00LogDown q11EdgeS005G012082P00LogUp q11EdgeS005G012082P00LogY q11EdgeS005G012082P00LogH0 q11EdgeS005G012082P00LogP6 q11EdgeS005G012082P00LogPositive
    q11EdgeS005G012082P00LogDown_exact q11EdgeS005G012082P00LogUp_exact q11EdgeS005G012082P00LogY_exact q11EdgeS005G012082P00LogH0_exact q11EdgeS005G012082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P00LogDown = N3.frac (882753989235) (1099511627776) := by simp only [q11EdgeS005G012082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P00LogUp = N3.frac (220688497309) (274877906944) := by simp only [q11EdgeS005G012082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P00LogY = N3.frac (-216757638541) (1982265617011) := by simp only [q11EdgeS005G012082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P00LogH0 = N3.frac (3258830102442957167612912725100579512004092798451661258752704561598403029480803420574220560118729787823326234754672678983185868) (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465) := by simp only [q11EdgeS005G012082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P00LogP6 = N3.frac (10757043664802700796119767379855075643677859138080833613006608943954736824155837607386494336694309034709469200345626123853293525393628081) (3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721) := by simp only [q11EdgeS005G012082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (882753989235 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1982265617011 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-216757638541 : Int) * 1 < (0 : Int) * 1982265617011 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082P00LogY) = N3.frac (216757638541) (1982265617011) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-216757638541) (1982265617011))
  have hInt18 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-216757638541 : Int) * (3258830102442957167612912725100579512004092798451661258752704561598403029480803420574220560118729787823326234754672678983185868 : Int) * (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 : Int) = (-706376317411860510808584888271530711732613317319406355585691807869108513067039354735103302833026191393058171161275852361805529792563338588 : Int) * 1982265617011 * 3245799728712171242753756377860974719920605519105266961767779682857640899779416158501117455109295629737646225243574819524792465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0) = N3.frac (-706376317411860510808584888271530711732613317319406355585691807869108513067039354735103302833026191393058171161275852361805529792563338588) (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-706376317411860510808584888271530711732613317319406355585691807869108513067039354735103302833026191393058171161275852361805529792563338588 : Int) * (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 : Int) = (-1412752634823721021617169776543061423465226634638812711171383615738217026134078709470206605666052382786116342322551704723611059585126677176 : Int) * 1 * 6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) = N3.frac (-1412752634823721021617169776543061423465226634638812711171383615738217026134078709470206605666052382786116342322551704723611059585126677176) (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7296322553091188740528818095573417478501348871356718492360188724695397938380453943020249218815528172282545388910109637330876112957451547764248021388336598284931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (216757638541 : Int) * (10757043664802700796119767379855075643677859138080833613006608943954736824155837607386494336694309034709469200345626123853293525393628081 : Int) * (7296322553091188740528818095573417478501348871356718492360188724695397938380453943020249218815528172282545388910109637330876112957451547764248021388336598284931 : Int) = (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821 : Int) * 1982265617011 * 3680799631733056460808175574839992569561937245210028370614107469846026571227234100149732680206136629367908713510749776316307798531508384620486220721 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) = N3.frac (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821) (7296322553091188740528818095573417478501348871356718492360188724695397938380453943020249218815528172282545388910109637330876112957451547764248021388336598284931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1982265617011 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-216757638541 : Int) * (-216757638541 : Int) * (3929376976384000532574121 : Int) = (46983873865870808608681 : Int) * 1982265617011 * 1982265617011 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) = N3.frac (46983873865870808608681) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082P00LogY ^ 2) = (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogY) := pow_two q11EdgeS005G012082P00LogY
  have hBridge39 : (q11EdgeS005G012082P00LogY ^ 2) = N3.frac (46983873865870808608681) (3929376976384000532574121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3929376976384000532574121 - (46983873865870808608681 : Int) * 1) * (3929376976384000532574121 : Int) = (3882393102518129723965440 : Int) * 1 * 3929376976384000532574121 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2)) = N3.frac (3882393102518129723965440) (3929376976384000532574121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7296322553091188740528818095573417478501348871356718492360188724695397938380453943020249218815528172282545388910109637330876112957451547764248021388336598284931 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3929376976384000532574121 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7209079842458060718970285847165183997503377694388202030353922994461640829979388080926129751449169943620814774780387529757298429596432022188913488115569356963840 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3882393102518129723965440 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821 : Int) * 3929376976384000532574121 * (7209079842458060718970285847165183997503377694388202030353922994461640829979388080926129751449169943620814774780387529757298429596432022188913488115569356963840 : Int) = (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821 : Int) * 7296322553091188740528818095573417478501348871356718492360188724695397938380453943020249218815528172282545388910109637330876112957451547764248021388336598284931 * (3882393102518129723965440 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))) = N3.frac (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821) (7209079842458060718970285847165183997503377694388202030353922994461640829979388080926129751449169943620814774780387529757298429596432022188913488115569356963840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7209079842458060718970285847165183997503377694388202030353922994461640829979388080926129751449169943620814774780387529757298429596432022188913488115569356963840 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821 : Int) * (3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920 : Int) = (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821 : Int) * 1 * 7209079842458060718970285847165183997503377694388202030353922994461640829979388080926129751449169943620814774780387529757298429596432022188913488115569356963840 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2)))) = N3.frac (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821) (3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G012082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G012082P00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((220688497309 : Int) * 1099511627776 - (882753989235 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082P00LogUp - q11EdgeS005G012082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (882753989235 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (882753989235 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (882753989235 : Int) = (1 : Int) * 1099511627776 * (882753989235 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P00LogUp - q11EdgeS005G012082P00LogDown) / q11EdgeS005G012082P00LogDown) = N3.frac (1) (882753989235) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1412752634823721021617169776543061423465226634638812711171383615738217026134078709470206605666052382786116342322551704723611059585126677176 : Int) * 3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920 - (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821 : Int) * 6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115) * (832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520 : Int) = (-182828702834002903189734610205851719503545473168210657958955727400564038203838907783879494040256876829132328763526718914015712657577047275704191321014502692221899 : Int) * 6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 * 3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) = N3.frac (-182828702834002903189734610205851719503545473168210657958955727400564038203838907783879494040256876829132328763526718914015712657577047275704191321014502692221899) (832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-182828702834002903189734610205851719503545473168210657958955727400564038203838907783879494040256876829132328763526718914015712657577047275704191321014502692221899 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520) * (79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 : Int) = (37605229480859452142799626893233001618885053699447440977028640443950114718107551183677439106386712332401624359402722729165316341713165093405853392567025095035446446916718339109 : Int) * 832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) + ((q11EdgeS005G012082P00LogK : Rat) * L2.lo)) = N3.frac (37605229480859452142799626893233001618885053699447440977028640443950114718107551183677439106386712332401624359402722729165316341713165093405853392567025095035446446916718339109) (79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1412752634823721021617169776543061423465226634638812711171383615738217026134078709470206605666052382786116342322551704723611059585126677176 : Int) * 3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920 + (2331671382465057783245901473067629131336538302896839140728049617717878571595153325556976011118328590557305747878489539624519096089647640325985469821 : Int) * 6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115) * (832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520 : Int) = (-182828702832925671011035753509992113022988228509533177263017387717547679280453247883802533203849553911995660954689243658495850490270519453310774111183897405164597 : Int) * 6434037201929768540942765549098561513561292012261933962628481140339311437877113585228560965085209995923501094737289923388655705444948622115 * 3604539921229030359485142923582591998751688847194101015176961497230820414989694040463064875724584971810407387390193764878649214798216011094456744057784678481920 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) = N3.frac (-182828702832925671011035753509992113022988228509533177263017387717547679280453247883802533203849553911995660954689243658495850490270519453310774111183897405164597) (832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (882753989235 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (166529744360781202608213603069515750342328024740367466901175621172063903172523864669393597258475825697640821297426951937393593723677579712563901575469652145864704 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-182828702832925671011035753509992113022988228509533177263017387717547679280453247883802533203849553911995660954689243658495850490270519453310774111183897405164597 : Int) * 882753989235 + (1 : Int) * 832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520) * (166529744360781202608213603069515750342328024740367466901175621172063903172523864669393597258475825697640821297426951937393593723677579712563901575469652145864704 : Int) = (-36565740566396486236418746962881545360583232533393679653159536595164696942753236429666552500504548159046415051066898464684569681234053139499856021013890095383153 : Int) * 832648721803906013041068015347578751711640123701837334505878105860319515862619323346967986292379128488204106487134759686967968618387898562819507877348260729323520 * 882753989235 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) + ((q11EdgeS005G012082P00LogUp - q11EdgeS005G012082P00LogDown) / q11EdgeS005G012082P00LogDown)) = N3.frac (-36565740566396486236418746962881545360583232533393679653159536595164696942753236429666552500504548159046415051066898464684569681234053139499856021013890095383153) (166529744360781202608213603069515750342328024740367466901175621172063903172523864669393597258475825697640821297426951937393593723677579712563901575469652145864704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (166529744360781202608213603069515750342328024740367466901175621172063903172523864669393597258475825697640821297426951937393593723677579712563901575469652145864704 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-36565740566396486236418746962881545360583232533393679653159536595164696942753236429666552500504548159046415051066898464684569681234053139499856021013890095383153 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 166529744360781202608213603069515750342328024740367466901175621172063903172523864669393597258475825697640821297426951937393593723677579712563901575469652145864704) * (79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 : Int) = (37605229481052139368949521999858358170405437392817290987411262642860102246391490902058085912492970281968200505956201515546186050527205881855320020123200337828429836568717646811 : Int) * 166529744360781202608213603069515750342328024740367466901175621172063903172523864669393597258475825697640821297426951937393593723677579712563901575469652145864704 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) + ((q11EdgeS005G012082P00LogUp - q11EdgeS005G012082P00LogDown) / q11EdgeS005G012082P00LogDown)) + ((q11EdgeS005G012082P00LogK : Rat) * L2.hi)) = N3.frac (37605229481052139368949521999858358170405437392817290987411262642860102246391490902058085912492970281968200505956201515546186050527205881855320020123200337828429836568717646811) (79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (520698304324 : Int) * 79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 ≤ (37605229480859452142799626893233001618885053699447440977028640443950114718107551183677439106386712332401624359402722729165316341713165093405853392567025095035446446916718339109 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (37605229480859452142799626893233001618885053699447440977028640443950114718107551183677439106386712332401624359402722729165316341713165093405853392567025095035446446916718339109 : Int) * 1099511627776 < ((520698304324 : Int)+1) * 79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) + ((q11EdgeS005G012082P00LogK : Rat) * L2.lo))) = N3.frac (520698304324) 1099511627776 := root129_rdn_cert (520698304324 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((520698304328 : Int)-1) * 79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 < (37605229481052139368949521999858358170405437392817290987411262642860102246391490902058085912492970281968200505956201515546186050527205881855320020123200337828429836568717646811 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (37605229481052139368949521999858358170405437392817290987411262642860102246391490902058085912492970281968200505956201515546186050527205881855320020123200337828429836568717646811 : Int) * 1099511627776 ≤ (520698304328 : Int) * 79407570057287789634806443724401354952968609209235890818202791772872878633748943648049162511098778580494318627084232300469204770888128143579436099753213952000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) + ((q11EdgeS005G012082P00LogUp - q11EdgeS005G012082P00LogDown) / q11EdgeS005G012082P00LogDown)) + ((q11EdgeS005G012082P00LogK : Rat) * L2.hi))) = N3.frac (520698304328) 1099511627776 := root129_rup_cert (520698304328 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082P00LogPositive.lo = N3.frac (130174576081) (274877906944) := by simp only [q11EdgeS005G012082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082P00LogPositive.hi = N3.frac (65087288041) (137438953472) := by simp only [q11EdgeS005G012082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (520698304324 : Int) * 274877906944 = (130174576081 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) + ((q11EdgeS005G012082P00LogK : Rat) * L2.lo))) = q11EdgeS005G012082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (520698304328 : Int) * 137438953472 = (65087288041 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082P00LogY * q11EdgeS005G012082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P00LogY) * q11EdgeS005G012082P00LogP6) / ((1 : Rat) - (q11EdgeS005G012082P00LogY ^ 2))))) + ((q11EdgeS005G012082P00LogUp - q11EdgeS005G012082P00LogDown) / q11EdgeS005G012082P00LogDown)) + ((q11EdgeS005G012082P00LogK : Rat) * L2.hi))) = q11EdgeS005G012082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082P00LogValue : QI := ⟨((130174576081 : Rat) / 274877906944), ((65087288041 : Rat) / 137438953472)⟩
theorem q11EdgeS005G012082P00LogValue_exact : logI q11EdgeS005G012082P00LogArgument = q11EdgeS005G012082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P00LogArgument q11EdgeS005G012082P00LogK q11EdgeS005G012082P00LogPositive q11EdgeS005G012082P00LogValue q11EdgeS005G012082P00LogK_exact q11EdgeS005G012082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P00LogArgument = N3.frac (1028585567557112659148867684839134075252721) (640575860026164198494969842909218025000000) := by simp only [q11EdgeS005G012082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (640575860026164198494969842909218025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 640575860026164198494969842909218025000000 < (1028585567557112659148867684839134075252721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P00LogPositive.lo = N3.frac (130174576081) (274877906944) := by simp only [q11EdgeS005G012082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P00LogPositive.hi = N3.frac (65087288041) (137438953472) := by simp only [q11EdgeS005G012082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P00LogValue.lo = N3.frac (130174576081) (274877906944) := by simp only [q11EdgeS005G012082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P00LogValue.hi = N3.frac (65087288041) (137438953472) := by simp only [q11EdgeS005G012082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (130174576081 : Int) * 274877906944 = (130174576081 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P00LogPositive.lo = q11EdgeS005G012082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (65087288041 : Int) * 137438953472 = (65087288041 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P00LogPositive.hi = q11EdgeS005G012082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P00AtanMagnitude : Rat := ((478633495396834198311 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P00AtanReduced : Rat := ((478633495396834198311 : Rat) / 894145147412500000000)
def q11EdgeS005G012082P00AtanRatio : Rat := ((63121843381168396622 : Rat) / 2266923790221834198311)
def q11EdgeS005G012082P00AtanDown : Rat := ((1913474139 : Rat) / 68719476736)
def q11EdgeS005G012082P00AtanUp : Rat := ((30615586225 : Rat) / 1099511627776)
def q11EdgeS005G012082P00AtanIndex : Nat := 2
theorem q11EdgeS005G012082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P00AtanArgument = q11EdgeS005G012082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P00AtanArgument = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 894145147412500000000 ≤ (478633495396834198311 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P00AtanMagnitude = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (478633495396834198311 : Int) * 894145147412500000000 = (478633495396834198311 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P00AtanArgument = q11EdgeS005G012082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P00AtanMagnitude = q11EdgeS005G012082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P00AtanMagnitude = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (478633495396834198311 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P00AtanReduced = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (478633495396834198311 : Int) * 894145147412500000000 = (478633495396834198311 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P00AtanMagnitude = q11EdgeS005G012082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P00AtanIndex_exact : atIdx q11EdgeS005G012082P00AtanReduced = q11EdgeS005G012082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P00AtanReduced = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 894145147412500000000 ≤ (478633495396834198311 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 894145147412500000000 ≤ (478633495396834198311 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (478633495396834198311 : Int) * 8 < (5 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G012082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G012082P00AtanIndex]
theorem q11EdgeS005G012082P00AtanRatio_exact : (q11EdgeS005G012082P00AtanReduced - (q11EdgeS005G012082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P00AtanReduced * ((q11EdgeS005G012082P00AtanIndex : Rat) / 4)) = q11EdgeS005G012082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P00AtanReduced = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G012082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G012082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G012082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((478633495396834198311 : Int) * 2 - (1 : Int) * 894145147412500000000) * (894145147412500000000 : Int) = (31560921690584198311 : Int) * 894145147412500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P00AtanReduced - ((q11EdgeS005G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (31560921690584198311) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1788290294825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (478633495396834198311 : Int) * (1 : Int) * (1788290294825000000000 : Int) = (478633495396834198311 : Int) * 894145147412500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P00AtanReduced * ((q11EdgeS005G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (478633495396834198311) (1788290294825000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1788290294825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1788290294825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1788290294825000000000 + (478633495396834198311 : Int) * 1) * (1788290294825000000000 : Int) = (2266923790221834198311 : Int) * 1 * 1788290294825000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P00AtanReduced * ((q11EdgeS005G012082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2266923790221834198311) (1788290294825000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1788290294825000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2266923790221834198311 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2266923790221834198311 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (31560921690584198311 : Int) * 1788290294825000000000 * (2266923790221834198311 : Int) = (63121843381168396622 : Int) * 894145147412500000000 * (2266923790221834198311 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P00AtanReduced - ((q11EdgeS005G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P00AtanReduced * ((q11EdgeS005G012082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (63121843381168396622) (2266923790221834198311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P00AtanRatio = N3.frac (63121843381168396622) (2266923790221834198311) := by simp only [q11EdgeS005G012082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2266923790221834198311 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2266923790221834198311 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (63121843381168396622 : Int) * 2266923790221834198311 = (63121843381168396622 : Int) * 2266923790221834198311 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P00AtanReduced - ((q11EdgeS005G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P00AtanReduced * ((q11EdgeS005G012082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P00AtanDown_exact : rdn q11EdgeS005G012082P00AtanRatio = q11EdgeS005G012082P00AtanDown := by
  have hBridge1 : q11EdgeS005G012082P00AtanRatio = N3.frac (63121843381168396622) (2266923790221834198311) := by simp only [q11EdgeS005G012082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2266923790221834198311 : Nat) := by decide +kernel
  have hInt3 : (30615586224 : Int) * 2266923790221834198311 ≤ (63121843381168396622 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (63121843381168396622 : Int) * 1099511627776 < ((30615586224 : Int)+1) * 2266923790221834198311 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P00AtanRatio) = N3.frac (30615586224) 1099511627776 := root129_rdn_cert (30615586224 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30615586224 : Int) * 68719476736 = (1913474139 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P00AtanRatio) = q11EdgeS005G012082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P00AtanUp_exact : rup q11EdgeS005G012082P00AtanRatio = q11EdgeS005G012082P00AtanUp := by
  have hBridge1 : q11EdgeS005G012082P00AtanRatio = N3.frac (63121843381168396622) (2266923790221834198311) := by simp only [q11EdgeS005G012082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2266923790221834198311 : Nat) := by decide +kernel
  have hInt3 : ((30615586225 : Int)-1) * 2266923790221834198311 < (63121843381168396622 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (63121843381168396622 : Int) * 1099511627776 ≤ (30615586225 : Int) * 2266923790221834198311 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P00AtanRatio) = N3.frac (30615586225) 1099511627776 := root129_rup_cert (30615586225 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P00AtanUp = N3.frac (30615586225) (1099511627776) := by simp only [q11EdgeS005G012082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30615586225 : Int) * 1099511627776 = (30615586225 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P00AtanRatio) = q11EdgeS005G012082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P00AtanH0 : Rat := ((903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917 : Rat) / (385 * 2 ^ 360))
def q11EdgeS005G012082P00AtanH1 : Rat := ((191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS005G012082P00AtanH2 : Rat := ((8104558328224579511685487237478384665385801289253266366943576824197 : Rat) / (385 * 2 ^ 216))
def q11EdgeS005G012082P00AtanH3 : Rat := ((245160362100177129074853742552263967666571415 : Rat) / (77 * 2 ^ 144))
def q11EdgeS005G012082P00AtanH4 : Rat := ((51913078862040501228767 : Rat) / (99 * 2 ^ 72))
def q11EdgeS005G012082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P00AtanP1 : Rat := ((3661383280621791321 : Rat) / (1 * 2 ^ 72))
def q11EdgeS005G012082P00AtanP2 : Rat := ((13405727527616791093103650206870925041 : Rat) / (1 * 2 ^ 144))
def q11EdgeS005G012082P00AtanP3 : Rat := ((49083506634187422183905536689967698715302910237735369161 : Rat) / (1 * 2 ^ 216))
def q11EdgeS005G012082P00AtanP4 : Rat := ((179713530544702602399836478137389604413956538511303305182578927319040851681 : Rat) / (1 * 2 ^ 288))
def q11EdgeS005G012082P00AtanP5 : Rat := ((658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601 : Rat) / (1 * 2 ^ 360))
def q11EdgeS005G012082P00AtanP6 : Rat := ((2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS005G012082P00AtanH6_exact : hsum (-q11EdgeS005G012082P00AtanDown ^ 2) 6 0 = q11EdgeS005G012082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge8 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (-3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P00AtanH5_exact : hsum (-q11EdgeS005G012082P00AtanDown ^ 2) 5 1 = q11EdgeS005G012082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge8 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (-3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3661383280621791321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH6)) = q11EdgeS005G012082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P00AtanDown ^ 2) 5 0 q11EdgeS005G012082P00AtanH6 q11EdgeS005G012082P00AtanH5 q11EdgeS005G012082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_172e2407a50b9459 : q11EdgeS005G012082P00AtanH4 = N3.frac (51913078862040501228767) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanH4_exact : hsum (-q11EdgeS005G012082P00AtanDown ^ 2) 4 2 = q11EdgeS005G012082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge8 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (-3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P00AtanH4 = N3.frac (51913078862040501228767) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_172e2407a50b9459
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3661383280621791321 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-3661383280621791321 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH5) = N3.frac (-3661383280621791321) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-3661383280621791321 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51913078862040501228767 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH5)) = N3.frac (51913078862040501228767) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51913078862040501228767 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51913078862040501228767 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH5)) = q11EdgeS005G012082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P00AtanDown ^ 2) 4 1 q11EdgeS005G012082P00AtanH5 q11EdgeS005G012082P00AtanH4 q11EdgeS005G012082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_56cbc4e1c7ae721d : q11EdgeS005G012082P00AtanH3 = N3.frac (245160362100177129074853742552263967666571415) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanH3_exact : hsum (-q11EdgeS005G012082P00AtanDown ^ 2) 3 3 = q11EdgeS005G012082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge8 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (-3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P00AtanH3 = N3.frac (245160362100177129074853742552263967666571415) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_56cbc4e1c7ae721d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P00AtanH4 = N3.frac (51913078862040501228767) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_172e2407a50b9459
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3661383280621791321 : Int) * (51913078862040501228767 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-21119297665675068862736920981144128459023 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH4) = N3.frac (-21119297665675068862736920981144128459023) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-21119297665675068862736920981144128459023 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245160362100177129074853742552263967666571415 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH4)) = N3.frac (245160362100177129074853742552263967666571415) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245160362100177129074853742552263967666571415 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245160362100177129074853742552263967666571415 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH4)) = q11EdgeS005G012082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P00AtanDown ^ 2) 3 2 q11EdgeS005G012082P00AtanH4 q11EdgeS005G012082P00AtanH3 q11EdgeS005G012082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_efb9dc50ae940c19 : q11EdgeS005G012082P00AtanH2 = N3.frac (8104558328224579511685487237478384665385801289253266366943576824197) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanH2_exact : hsum (-q11EdgeS005G012082P00AtanDown ^ 2) 2 4 = q11EdgeS005G012082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge8 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (-3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P00AtanH2 = N3.frac (8104558328224579511685487237478384665385801289253266366943576824197) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_efb9dc50ae940c19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P00AtanH3 = N3.frac (245160362100177129074853742552263967666571415) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_56cbc4e1c7ae721d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3661383280621791321 : Int) * (245160362100177129074853742552263967666571415 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-897626050864772810840178832847724633824211317803039927673689215 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH3) = N3.frac (-897626050864772810840178832847724633824211317803039927673689215) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-897626050864772810840178832847724633824211317803039927673689215 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8104558328224579511685487237478384665385801289253266366943576824197 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH3)) = N3.frac (8104558328224579511685487237478384665385801289253266366943576824197) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8104558328224579511685487237478384665385801289253266366943576824197 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8104558328224579511685487237478384665385801289253266366943576824197 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH3)) = q11EdgeS005G012082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P00AtanDown ^ 2) 2 3 q11EdgeS005G012082P00AtanH3 q11EdgeS005G012082P00AtanH2 q11EdgeS005G012082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3771fc940e77b6ee : q11EdgeS005G012082P00AtanH1 = N3.frac (191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanH1_exact : hsum (-q11EdgeS005G012082P00AtanDown ^ 2) 1 5 = q11EdgeS005G012082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge8 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (-3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P00AtanH1 = N3.frac (191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_3771fc940e77b6ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P00AtanH2 = N3.frac (8104558328224579511685487237478384665385801289253266366943576824197) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_efb9dc50ae940c19
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3661383280621791321 : Int) * (8104558328224579511685487237478384665385801289253266366943576824197 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-29673894359785571538144120469197201021172293099910733519601848485377112592142437394237 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH2) = N3.frac (-29673894359785571538144120469197201021172293099910733519601848485377112592142437394237) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-29673894359785571538144120469197201021172293099910733519601848485377112592142437394237 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH2)) = N3.frac (191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH2)) = q11EdgeS005G012082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P00AtanDown ^ 2) 1 4 q11EdgeS005G012082P00AtanH2 q11EdgeS005G012082P00AtanH1 q11EdgeS005G012082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_137634bc71b8388d : q11EdgeS005G012082P00AtanH0 = N3.frac (903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanH0_exact : hsum (-q11EdgeS005G012082P00AtanDown ^ 2) 0 6 = q11EdgeS005G012082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge8 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (-3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P00AtanH0 = N3.frac (903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_137634bc71b8388d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P00AtanH1 = N3.frac (191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_3771fc940e77b6ee
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3661383280621791321 : Int) * (191380424334688500515207733175118431835612101177679139014019825558410275012048922268043849 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-233572361965777428885086496277646711781034089960045470675194214149916689721157070031316872443039340318544843 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH1) = N3.frac (-233572361965777428885086496277646711781034089960045470675194214149916689721157070031316872443039340318544843) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-233572361965777428885086496277646711781034089960045470675194214149916689721157070031316872443039340318544843 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH1)) = N3.frac (903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P00AtanDown ^ 2)) * q11EdgeS005G012082P00AtanH1)) = q11EdgeS005G012082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P00AtanDown ^ 2) 0 5 q11EdgeS005G012082P00AtanH1 q11EdgeS005G012082P00AtanH0 q11EdgeS005G012082P00AtanH1_exact hBridge33
theorem q11EdgeS005G012082P00AtanP0_exact : (q11EdgeS005G012082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3dd046c175e00e06 : q11EdgeS005G012082P00AtanP1 = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanP1_exact : (q11EdgeS005G012082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P00AtanP1 = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3dd046c175e00e06
  have hBridge2 : q11EdgeS005G012082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge10 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3661383280621791321 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P00AtanP0 * (q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3661383280621791321 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (3661383280621791321 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P00AtanP0 * (q11EdgeS005G012082P00AtanDown ^ 2)) = q11EdgeS005G012082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00AtanDown ^ 2) 0 q11EdgeS005G012082P00AtanP0 q11EdgeS005G012082P00AtanP1 q11EdgeS005G012082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a90c1123eeb4be9 : q11EdgeS005G012082P00AtanP2 = N3.frac (13405727527616791093103650206870925041) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanP2_exact : (q11EdgeS005G012082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P00AtanP2 = N3.frac (13405727527616791093103650206870925041) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7a90c1123eeb4be9
  have hBridge2 : q11EdgeS005G012082P00AtanP1 = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_3dd046c175e00e06
  have hBridge3 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge10 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3661383280621791321 : Int) * (3661383280621791321 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (13405727527616791093103650206870925041 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P00AtanP1 * (q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (13405727527616791093103650206870925041) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13405727527616791093103650206870925041 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (13405727527616791093103650206870925041 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P00AtanP1 * (q11EdgeS005G012082P00AtanDown ^ 2)) = q11EdgeS005G012082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00AtanDown ^ 2) 1 q11EdgeS005G012082P00AtanP1 q11EdgeS005G012082P00AtanP2 q11EdgeS005G012082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_49685ab8e61227b8 : q11EdgeS005G012082P00AtanP3 = N3.frac (49083506634187422183905536689967698715302910237735369161) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanP3_exact : (q11EdgeS005G012082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P00AtanP3 = N3.frac (49083506634187422183905536689967698715302910237735369161) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_49685ab8e61227b8
  have hBridge2 : q11EdgeS005G012082P00AtanP2 = N3.frac (13405727527616791093103650206870925041) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_7a90c1123eeb4be9
  have hBridge3 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge10 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13405727527616791093103650206870925041 : Int) * (3661383280621791321 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (49083506634187422183905536689967698715302910237735369161 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P00AtanP2 * (q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (49083506634187422183905536689967698715302910237735369161) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49083506634187422183905536689967698715302910237735369161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (49083506634187422183905536689967698715302910237735369161 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P00AtanP2 * (q11EdgeS005G012082P00AtanDown ^ 2)) = q11EdgeS005G012082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00AtanDown ^ 2) 2 q11EdgeS005G012082P00AtanP2 q11EdgeS005G012082P00AtanP3 q11EdgeS005G012082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a45000dbe3396322 : q11EdgeS005G012082P00AtanP4 = N3.frac (179713530544702602399836478137389604413956538511303305182578927319040851681) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanP4_exact : (q11EdgeS005G012082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P00AtanP4 = N3.frac (179713530544702602399836478137389604413956538511303305182578927319040851681) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a45000dbe3396322
  have hBridge2 : q11EdgeS005G012082P00AtanP3 = N3.frac (49083506634187422183905536689967698715302910237735369161) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_49685ab8e61227b8
  have hBridge3 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge10 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49083506634187422183905536689967698715302910237735369161 : Int) * (3661383280621791321 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (179713530544702602399836478137389604413956538511303305182578927319040851681 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P00AtanP3 * (q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (179713530544702602399836478137389604413956538511303305182578927319040851681) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179713530544702602399836478137389604413956538511303305182578927319040851681 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (179713530544702602399836478137389604413956538511303305182578927319040851681 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P00AtanP3 * (q11EdgeS005G012082P00AtanDown ^ 2)) = q11EdgeS005G012082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00AtanDown ^ 2) 3 q11EdgeS005G012082P00AtanP3 q11EdgeS005G012082P00AtanP4 q11EdgeS005G012082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6fb71aa4e4fbf5f : q11EdgeS005G012082P00AtanP5 = N3.frac (658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanP5_exact : (q11EdgeS005G012082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P00AtanP5 = N3.frac (658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e6fb71aa4e4fbf5f
  have hBridge2 : q11EdgeS005G012082P00AtanP4 = N3.frac (179713530544702602399836478137389604413956538511303305182578927319040851681) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a45000dbe3396322
  have hBridge3 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge10 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179713530544702602399836478137389604413956538511303305182578927319040851681 : Int) * (3661383280621791321 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P00AtanP4 * (q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P00AtanP4 * (q11EdgeS005G012082P00AtanDown ^ 2)) = q11EdgeS005G012082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00AtanDown ^ 2) 4 q11EdgeS005G012082P00AtanP4 q11EdgeS005G012082P00AtanP5 q11EdgeS005G012082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b91b8eec17566e38 : q11EdgeS005G012082P00AtanP6 = N3.frac (2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanP6_exact : (q11EdgeS005G012082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P00AtanP6 = N3.frac (2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b91b8eec17566e38
  have hBridge2 : q11EdgeS005G012082P00AtanP5 = N3.frac (658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_e6fb71aa4e4fbf5f
  have hBridge3 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1913474139 : Int) * (1913474139 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (3661383280621791321 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P00AtanDown ^ 2) = (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanDown) := pow_two q11EdgeS005G012082P00AtanDown
  have hBridge10 : (q11EdgeS005G012082P00AtanDown ^ 2) = N3.frac (3661383280621791321) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (658000116037887714558213636484655934372109770372183479521762487327413297386242693299694060601 : Int) * (3661383280621791321 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P00AtanP5 * (q11EdgeS005G012082P00AtanDown ^ 2)) = N3.frac (2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P00AtanP5 * (q11EdgeS005G012082P00AtanDown ^ 2)) = q11EdgeS005G012082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P00AtanDown ^ 2) 5 q11EdgeS005G012082P00AtanP5 q11EdgeS005G012082P00AtanP6 q11EdgeS005G012082P00AtanP5_exact hBridge19
def q11EdgeS005G012082P00AtanSeries : QI := ⟨((106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909 : Rat) / (5005 * 2 ^ 468)), ((106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS005G012082P00AtanShifted : QI := ⟨((178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Rat) / (477313995361328125 * 2 ^ 468)), ((35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS005G012082P00AtanPositive : QI := ⟨((178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Rat) / (477313995361328125 * 2 ^ 468)), ((35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS005G012082P00AtanValue : QI := ⟨((540393614815 : Rat) / 1099511627776), ((540393614817 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_13bed7dbc1a00502 : q11EdgeS005G012082P00AtanSeries.lo = N3.frac (106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24dc3e9ab1c16287 : q11EdgeS005G012082P00AtanSeries.hi = N3.frac (106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanSeries_exact : atser q11EdgeS005G012082P00AtanRatio = q11EdgeS005G012082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P00AtanRatio q11EdgeS005G012082P00AtanDown q11EdgeS005G012082P00AtanUp q11EdgeS005G012082P00AtanH0 q11EdgeS005G012082P00AtanP6 q11EdgeS005G012082P00AtanSeries
    q11EdgeS005G012082P00AtanDown_exact q11EdgeS005G012082P00AtanUp_exact q11EdgeS005G012082P00AtanH0_exact q11EdgeS005G012082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P00AtanDown = N3.frac (1913474139) (68719476736) := by simp only [q11EdgeS005G012082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P00AtanUp = N3.frac (30615586225) (1099511627776) := by simp only [q11EdgeS005G012082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P00AtanH0 = N3.frac (903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_137634bc71b8388d
  have hBridge7 : q11EdgeS005G012082P00AtanP6 = N3.frac (2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b91b8eec17566e38
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 68719476736 ≤ (1913474139 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G012082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (1913474139 : Int) * (903955322005960015308564943267617108827856747239743104751631829825750557979403093663492797505692911326976420917 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (1729695131469822093160983124144587493896052488639908063945815524420822568958407914381688236439907091099789554487458165463 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanH0) = N3.frac (1729695131469822093160983124144587493896052488639908063945815524420822568958407914381688236439907091099789554487458165463) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1913474139 : Int) * (2409190623508320685970207483377739803092828021229075408689930194618016077943214772964425554093222770116949843921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4609923954004457083922732143907577481489078634996378789409037297116810748630549778590184664748127365784725531902919859019 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanP6) = N3.frac (4609923954004457083922732143907577481489078634996378789409037297116810748630549778590184664748127365784725531902919859019) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (4609923954004457083922732143907577481489078634996378789409037297116810748630549778590184664748127365784725531902919859019 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (4609923954004457083922732143907577481489078634996378789409037297116810748630549778590184664748127365784725531902919859019 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanP6) / (13 : Rat)) = N3.frac (4609923954004457083922732143907577481489078634996378789409037297116810748630549778590184664748127365784725531902919859019) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((1729695131469822093160983124144587493896052488639908063945815524420822568958407914381688236439907091099789554487458165463 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (4609923954004457083922732143907577481489078634996378789409037297116810748630549778590184664748127365784725531902919859019 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanH0) - ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanP6) / (13 : Rat))) = N3.frac (106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((1729695131469822093160983124144587493896052488639908063945815524420822568958407914381688236439907091099789554487458165463 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (4609923954004457083922732143907577481489078634996378789409037297116810748630549778590184664748127365784725531902919859019 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (106187306087666600415047481719623407173534727461762677851206420919946871217759855934846052317509581164550609212200944673350339571667724048878539 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanH0) + ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanP6) / (13 : Rat))) = N3.frac (106187306087666600415047481719623407173534727461762677851206420919946871217759855934846052317509581164550609212200944673350339571667724048878539) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((30615586225 : Int) * 68719476736 - (1913474139 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge43 : (q11EdgeS005G012082P00AtanUp - q11EdgeS005G012082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((106187306087666600415047481719623407173534727461762677851206420919946871217759855934846052317509581164550609212200944673350339571667724048878539 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanH0) + ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P00AtanUp - q11EdgeS005G012082P00AtanDown)) = N3.frac (106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G012082P00AtanSeries.lo = N3.frac (106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_13bed7dbc1a00502
  have hBridge52 : q11EdgeS005G012082P00AtanSeries.hi = N3.frac (106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_24dc3e9ab1c16287
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanH0) - ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanP6) / (13 : Rat))) = q11EdgeS005G012082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanH0) + ((q11EdgeS005G012082P00AtanDown * q11EdgeS005G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P00AtanUp - q11EdgeS005G012082P00AtanDown)) = q11EdgeS005G012082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_770306672180e588 : q11EdgeS005G012082P00AtanShifted.lo = N3.frac (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0ca76dd42597c5a : q11EdgeS005G012082P00AtanShifted.hi = N3.frac (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanShifted_exact : atanS q11EdgeS005G012082P00AtanReduced = q11EdgeS005G012082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P00AtanReduced q11EdgeS005G012082P00AtanRatio q11EdgeS005G012082P00AtanIndex q11EdgeS005G012082P00AtanSeries q11EdgeS005G012082P00AtanShifted
    q11EdgeS005G012082P00AtanIndex_exact q11EdgeS005G012082P00AtanRatio_exact q11EdgeS005G012082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P00AtanSeries.lo = N3.frac (106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_13bed7dbc1a00502
  have hBridge9 : q11EdgeS005G012082P00AtanSeries.hi = N3.frac (106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_24dc3e9ab1c16287
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (106187306087666600411497840275039975218914223710953843190459830370999659549914897216066108041064057835036167020344886601696100912102475757433909 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G012082P00AtanSeries.lo) = N3.frac (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (106187306091135903369816151312670897921443760945687519741770411409628933793003900846237841378338349140188413859295305426065795790918727963855819 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G012082P00AtanSeries.hi) = N3.frac (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082P00AtanShifted.lo = N3.frac (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_770306672180e588
  have hBridge21 : q11EdgeS005G012082P00AtanShifted.hi = N3.frac (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0ca76dd42597c5a
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G012082P00AtanSeries.lo) = q11EdgeS005G012082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G012082P00AtanSeries.hi) = q11EdgeS005G012082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a76cdfcb3462d477 : q11EdgeS005G012082P00AtanPositive.lo = N3.frac (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e24da97fc573d65c : q11EdgeS005G012082P00AtanPositive.hi = N3.frac (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P00AtanPositive_exact : atanP q11EdgeS005G012082P00AtanMagnitude = q11EdgeS005G012082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P00AtanMagnitude q11EdgeS005G012082P00AtanReduced q11EdgeS005G012082P00AtanShifted q11EdgeS005G012082P00AtanPositive
    q11EdgeS005G012082P00AtanReduced_exact q11EdgeS005G012082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P00AtanMagnitude = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (478633495396834198311 : Int) * 1 ≤ (1 : Int) * 894145147412500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P00AtanShifted.lo = N3.frac (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_770306672180e588
  have hBridge10 : q11EdgeS005G012082P00AtanShifted.hi = N3.frac (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0ca76dd42597c5a
  have hBridge11 : q11EdgeS005G012082P00AtanPositive.lo = N3.frac (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a76cdfcb3462d477
  have hBridge12 : q11EdgeS005G012082P00AtanPositive.hi = N3.frac (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e24da97fc573d65c
  have hInt13 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P00AtanShifted.lo = q11EdgeS005G012082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P00AtanShifted.hi = q11EdgeS005G012082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P00AtanValue_exact : atanI q11EdgeS005G012082P00AtanArgument = q11EdgeS005G012082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P00AtanArgument q11EdgeS005G012082P00AtanMagnitude q11EdgeS005G012082P00AtanPositive q11EdgeS005G012082P00AtanValue
    q11EdgeS005G012082P00AtanMagnitude_exact q11EdgeS005G012082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P00AtanArgument = N3.frac (478633495396834198311) (894145147412500000000) := by simp only [q11EdgeS005G012082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (894145147412500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 894145147412500000000 ≤ (478633495396834198311 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P00AtanPositive.lo = N3.frac (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a76cdfcb3462d477
  have hBridge10 : q11EdgeS005G012082P00AtanPositive.hi = N3.frac (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e24da97fc573d65c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (540393614815 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) ≤ (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95983204288054378812122040324898278881897957133779033615145376164657806346246772579956625392821461056628067176134458553209838871058092911129255619785750740992 rfl
  have hInt13 : (178793827497169224802271598268708732784089705147443396743683147998408697655851432681113619035356398852161859486967187378003289200595849176518810306543972961317 : Int) * 1099511627776 < ((540393614815 : Int)+1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 267799577221896869907814525523047990562099543890223655555740468525252157354508888044801995489417203506533574887801763502524229244063542416870744380214249259007 rfl
  have hBridge14 : (rdn q11EdgeS005G012082P00AtanPositive.lo) = N3.frac (540393614815) 1099511627776 := root129_rdn_cert (540393614815 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((540393614817 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19196641012048931961312233494434900568329846175887421916761988392831882523893257538653932368897923001342592262238451850632481178878097165393021007902019682303 rfl
  have hInt17 : (35758765499500016663070684132361831493118354147458944501202367367377485393770413023668314849365765377219193564024231270684648179373636694858149040642268138079 : Int) * 1099511627776 ≤ (540393614817 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53559915289941317782675079675154353320469654028913115917415180545150110216257874586297791807549809911289736150548792560514332444146229900206978992097980317696 rfl
  have hBridge18 : (rup q11EdgeS005G012082P00AtanPositive.hi) = N3.frac (540393614817) 1099511627776 := root129_rup_cert (540393614817 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082P00AtanValue.lo = N3.frac (540393614815) (1099511627776) := by simp only [q11EdgeS005G012082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082P00AtanValue.hi = N3.frac (540393614817) (1099511627776) := by simp only [q11EdgeS005G012082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (540393614815 : Int) * 1099511627776 = (540393614815 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082P00AtanPositive.lo) = q11EdgeS005G012082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (540393614817 : Int) * 1099511627776 = (540393614817 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082P00AtanPositive.hi) = q11EdgeS005G012082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082P00 : EV := ⟨⟨((25469500171 : Rat) / 274877906944), ((6367375043 : Rat) / 68719476736)⟩, ⟨((130174576081 : Rat) / 549755813888), ((65087288041 : Rat) / 274877906944)⟩, ⟨((540393614815 : Rat) / 1099511627776), ((540393614817 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082P00AtU_exact : edge q11EdgeS005G012082P00U q11EdgeS005G012082Y = q11EdgeS005G012082P00 := by
  refine q11Edge082_exact q11EdgeS005G012082P00U q11EdgeS005G012082Y q11EdgeS005G012082P00LogArgument q11EdgeS005G012082P00AtanArgument q11EdgeS005G012082P00LogValue q11EdgeS005G012082P00AtanValue q11EdgeS005G012082P00
    q11EdgeS005G012082P00LogArgument_exact q11EdgeS005G012082P00AtanArgument_exact q11EdgeS005G012082P00LogValue_exact q11EdgeS005G012082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P00U = N3.frac (478633495396834198311) (800359831592118445000) := by simp only [q11EdgeS005G012082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 800359831592118445000 ≤ (478633495396834198311 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P00LogValue.lo = N3.frac (130174576081) (274877906944) := by simp only [q11EdgeS005G012082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P00LogValue.hi = N3.frac (65087288041) (137438953472) := by simp only [q11EdgeS005G012082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (130174576081 : Int) * (549755813888 : Int) = (130174576081 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.lo) = N3.frac (130174576081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (65087288041 : Int) * (274877906944 : Int) = (65087288041 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.hi) = N3.frac (65087288041) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P00AtanValue.lo = N3.frac (540393614815) (1099511627776) := by simp only [q11EdgeS005G012082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P00AtanValue.hi = N3.frac (540393614817) (1099511627776) := by simp only [q11EdgeS005G012082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((130174576081 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-419581237807 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.lo) - (1 : Rat)) = N3.frac (-419581237807) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (478633495396834198311 : Int) * (-419581237807 : Int) * (440002470620187690577071964160000 : Int) = (-200825634454494729596477888743977 : Int) * 800359831592118445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.lo) - (1 : Rat))) = N3.frac (-200825634454494729596477888743977) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (540393614815 : Int) * (5500030882752346132213399552 : Int) = (3019939552372074493226171875 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P00AtanValue.lo) = N3.frac (3019939552372074493226171875) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-200825634454494729596477888743977 : Int) * 5500030882752346132213399552 + (3019939552372074493226171875 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (40769529735271229861615861256023 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P00AtanValue.lo)) = N3.frac (40769529735271229861615861256023) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((65087288041 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-209790618903 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.hi) - (1 : Rat)) = N3.frac (-209790618903) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (220001235310093845288535982080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (478633495396834198311 : Int) * (-209790618903 : Int) * (220001235310093845288535982080000 : Int) = (-100412817227008048050540527272833 : Int) * 800359831592118445000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.hi) - (1 : Rat))) = N3.frac (-100412817227008048050540527272833) (220001235310093845288535982080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (540393614817 : Int) * (5500030882752346132213399552 : Int) = (3019939552383251307568828125 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P00AtanValue.hi) = N3.frac (3019939552383251307568828125) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220001235310093845288535982080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (220001235310093845288535982080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-100412817227008048050540527272833 : Int) * 5500030882752346132213399552 + (3019939552383251307568828125 : Int) * 220001235310093845288535982080000) * (220001235310093845288535982080000 : Int) = (20384764868322004252212597727167 : Int) * 220001235310093845288535982080000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P00AtanValue.hi)) = N3.frac (20384764868322004252212597727167) (220001235310093845288535982080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt79 : (101878000684 : Int) * 440002470620187690577071964160000 ≤ (40769529735271229861615861256023 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (40769529735271229861615861256023 : Int) * 1099511627776 < ((101878000684 : Int)+1) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P00AtanValue.lo))) = N3.frac (101878000684) 1099511627776 := root129_rdn_cert (101878000684 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220001235310093845288535982080000 : Nat) := by decide +kernel
  have hInt83 : ((101878000688 : Int)-1) * 220001235310093845288535982080000 < (20384764868322004252212597727167 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (20384764868322004252212597727167 : Int) * 1099511627776 ≤ (101878000688 : Int) * 220001235310093845288535982080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P00AtanValue.hi))) = N3.frac (101878000688) 1099511627776 := root129_rup_cert (101878000688 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P00.g.lo = N3.frac (25469500171) (274877906944) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (101878000684 : Int) * 274877906944 = (25469500171 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P00AtanValue.lo))) = q11EdgeS005G012082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P00.g.hi = N3.frac (6367375043) (68719476736) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (101878000688 : Int) * 68719476736 = (6367375043 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P00AtanValue.hi))) = q11EdgeS005G012082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P00.l.lo = N3.frac (130174576081) (549755813888) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (130174576081 : Int) * 549755813888 = (130174576081 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.lo) = q11EdgeS005G012082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P00.l.hi = N3.frac (65087288041) (274877906944) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (65087288041 : Int) * 274877906944 = (65087288041 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P00LogValue.hi) = q11EdgeS005G012082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P00.a.lo = N3.frac (540393614815) (1099511627776) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (540393614815 : Int) * 1099511627776 = (540393614815 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P00AtanValue.lo = q11EdgeS005G012082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P00.a.hi = N3.frac (540393614817) (1099511627776) := by simp only [q11EdgeS005G012082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (540393614817 : Int) * 1099511627776 = (540393614817 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P00AtanValue.hi = q11EdgeS005G012082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P00_exact : edge (q11EdgeS005G012082X - pinnedEdge 0) q11EdgeS005G012082Y = q11EdgeS005G012082P00 := by
  rw [q11EdgeS005G012082P00U_exact]
  exact q11EdgeS005G012082P00AtU_exact

end Li2Lean.P0.Q11Data
end
