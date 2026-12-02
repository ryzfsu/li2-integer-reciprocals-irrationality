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

def q11EdgeS005G012082P01U : Rat := ((189294258223909696343 : Rat) / 400179915796059222500)
def q11EdgeS005G012082P01LogArgument : Rat := ((235706202356870542567931611604414467573649 : Rat) / 160143965006541049623742460727304506250000)
def q11EdgeS005G012082P01AtanArgument : Rat := ((189294258223909696343 : Rat) / 447072573706250000000)
theorem q11EdgeS005G012082P01U_exact : q11EdgeS005G012082X - pinnedEdge 1 = q11EdgeS005G012082P01U := by
  have hBridge1 : q11EdgeS005G012082X = N3.frac (678723453294863809561) (800359831592118445000) := by simp only [q11EdgeS005G012082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (800359831592118445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((678723453294863809561 : Int) * 32 - (12 : Int) * 800359831592118445000) * (400179915796059222500 : Int) = (189294258223909696343 : Int) * 800359831592118445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082X - pinnedEdge 1) = N3.frac (189294258223909696343) (400179915796059222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G012082P01U = N3.frac (189294258223909696343) (400179915796059222500) := by simp only [q11EdgeS005G012082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (189294258223909696343 : Int) * 400179915796059222500 = (189294258223909696343 : Int) * 400179915796059222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G012082X - pinnedEdge 1) = q11EdgeS005G012082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G012082P01LogArgument_exact : q11EdgeS005G012082P01U ^ 2 + q11EdgeS005G012082Y ^ 2 = q11EdgeS005G012082P01LogArgument := by
  have hBridge1 : q11EdgeS005G012082P01U = N3.frac (189294258223909696343) (400179915796059222500) := by simp only [q11EdgeS005G012082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (189294258223909696343 : Int) * (189294258223909696343 : Int) * (160143965006541049623742460727304506250000 : Int) = (35832316196540203706642549104414467573649 : Int) * 400179915796059222500 * 400179915796059222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P01U * q11EdgeS005G012082P01U) = N3.frac (35832316196540203706642549104414467573649) (160143965006541049623742460727304506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01U ^ 2) = (q11EdgeS005G012082P01U * q11EdgeS005G012082P01U) := pow_two q11EdgeS005G012082P01U
  have hBridge8 : (q11EdgeS005G012082P01U ^ 2) = N3.frac (35832316196540203706642549104414467573649) (160143965006541049623742460727304506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35832316196540203706642549104414467573649 : Int) * 25623034401046567939798793716368721 + (31979821785652854217806250000000000 : Int) * 160143965006541049623742460727304506250000) * (160143965006541049623742460727304506250000 : Int) = (235706202356870542567931611604414467573649 : Int) * 160143965006541049623742460727304506250000 * 25623034401046567939798793716368721 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G012082P01U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = N3.frac (235706202356870542567931611604414467573649) (160143965006541049623742460727304506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G012082P01LogArgument = N3.frac (235706202356870542567931611604414467573649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (235706202356870542567931611604414467573649 : Int) * 160143965006541049623742460727304506250000 = (235706202356870542567931611604414467573649 : Int) * 160143965006541049623742460727304506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G012082P01U ^ 2) + (q11EdgeS005G012082Y ^ 2)) = q11EdgeS005G012082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G012082P01AtanArgument_exact : q11EdgeS005G012082P01U / q11EdgeS005G012082Y = q11EdgeS005G012082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G012082P01U = N3.frac (189294258223909696343) (400179915796059222500) := by simp only [q11EdgeS005G012082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082Y = N3.frac (178829029482500000) (160071966318423689) := by simp only [q11EdgeS005G012082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (178829029482500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (189294258223909696343 : Int) * 160071966318423689 * (447072573706250000000 : Int) = (189294258223909696343 : Int) * 400179915796059222500 * (178829029482500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P01U / q11EdgeS005G012082Y) = N3.frac (189294258223909696343) (447072573706250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G012082P01AtanArgument = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (189294258223909696343 : Int) * 447072573706250000000 = (189294258223909696343 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P01U / q11EdgeS005G012082Y) = q11EdgeS005G012082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G012082P01LogK : Int := 1
def q11EdgeS005G012082P01LogDown : Rat := ((404576142191 : Rat) / 549755813888)
def q11EdgeS005G012082P01LogUp : Rat := ((809152284383 : Rat) / 1099511627776)
def q11EdgeS005G012082P01LogY : Rat := ((-145179671697 : Rat) / 954331956079)
theorem q11EdgeS005G012082P01LogK_exact : logRed q11EdgeS005G012082P01LogArgument = q11EdgeS005G012082P01LogK := by
  have hBridge1 : q11EdgeS005G012082P01LogArgument = N3.frac (235706202356870542567931611604414467573649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (160143965006541049623742460727304506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-70110237147646527195284914617112837771151 : Int) * 235706202356870542567931611604414467573649 + (103191011560981252130186294287596291034256 : Int) * 160143965006541049623742460727304506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G012082P01LogArgument.num = (235706202356870542567931611604414467573649 : Int) ∧ q11EdgeS005G012082P01LogArgument.den = (160143965006541049623742460727304506250000 : Nat) := N3.canonical hInt2 (-70110237147646527195284914617112837771151) (103191011560981252130186294287596291034256) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 235706202356870542567931611604414467573649 := by decide +kernel
  have hInt6 : (235706202356870542567931611604414467573649 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 235706202356870542567931611604414467573649 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (235706202356870542567931611604414467573649 : Int) * 1 * (320287930013082099247484921454609012500000 : Int) = (235706202356870542567931611604414467573649 : Int) * 160143965006541049623742460727304506250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P01LogArgument / pow2z (1 : Int)) = N3.frac (235706202356870542567931611604414467573649) (320287930013082099247484921454609012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (235706202356870542567931611604414467573649 : Int) * 3 ≤ (4 : Int) * 320287930013082099247484921454609012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G012082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (320287930013082099247484921454609012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 320287930013082099247484921454609012500000 ≤ (235706202356870542567931611604414467573649 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G012082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G012082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G012082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 235706202356870542567931611604414467573649 : Int) - (Nat.log2 160143965006541049623742460727304506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G012082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G012082P01LogDown_exact : rdn (q11EdgeS005G012082P01LogArgument / pow2z q11EdgeS005G012082P01LogK) = q11EdgeS005G012082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogArgument = N3.frac (235706202356870542567931611604414467573649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (320287930013082099247484921454609012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235706202356870542567931611604414467573649 : Int) * 1 * (320287930013082099247484921454609012500000 : Int) = (235706202356870542567931611604414467573649 : Int) * 160143965006541049623742460727304506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P01LogArgument / pow2z q11EdgeS005G012082P01LogK) = N3.frac (235706202356870542567931611604414467573649) (320287930013082099247484921454609012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320287930013082099247484921454609012500000 : Nat) := by decide +kernel
  have hInt17 : (809152284382 : Int) * 320287930013082099247484921454609012500000 ≤ (235706202356870542567931611604414467573649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (235706202356870542567931611604414467573649 : Int) * 1099511627776 < ((809152284382 : Int)+1) * 320287930013082099247484921454609012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G012082P01LogArgument / pow2z q11EdgeS005G012082P01LogK)) = N3.frac (809152284382) 1099511627776 := root129_rdn_cert (809152284382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P01LogDown = N3.frac (404576142191) (549755813888) := by simp only [q11EdgeS005G012082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (809152284382 : Int) * 549755813888 = (404576142191 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G012082P01LogArgument / pow2z q11EdgeS005G012082P01LogK)) = q11EdgeS005G012082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P01LogUp_exact : rup (q11EdgeS005G012082P01LogArgument / pow2z q11EdgeS005G012082P01LogK) = q11EdgeS005G012082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G012082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G012082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G012082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogArgument = N3.frac (235706202356870542567931611604414467573649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (160143965006541049623742460727304506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (320287930013082099247484921454609012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235706202356870542567931611604414467573649 : Int) * 1 * (320287930013082099247484921454609012500000 : Int) = (235706202356870542567931611604414467573649 : Int) * 160143965006541049623742460727304506250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P01LogArgument / pow2z q11EdgeS005G012082P01LogK) = N3.frac (235706202356870542567931611604414467573649) (320287930013082099247484921454609012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320287930013082099247484921454609012500000 : Nat) := by decide +kernel
  have hInt17 : ((809152284383 : Int)-1) * 320287930013082099247484921454609012500000 < (235706202356870542567931611604414467573649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (235706202356870542567931611604414467573649 : Int) * 1099511627776 ≤ (809152284383 : Int) * 320287930013082099247484921454609012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G012082P01LogArgument / pow2z q11EdgeS005G012082P01LogK)) = N3.frac (809152284383) 1099511627776 := root129_rup_cert (809152284383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G012082P01LogUp = N3.frac (809152284383) (1099511627776) := by simp only [q11EdgeS005G012082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (809152284383 : Int) * 1099511627776 = (809152284383 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G012082P01LogArgument / pow2z q11EdgeS005G012082P01LogK)) = q11EdgeS005G012082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G012082P01LogY_exact : logCoordinate q11EdgeS005G012082P01LogDown = q11EdgeS005G012082P01LogY := by
  have hBridge1 : q11EdgeS005G012082P01LogDown = N3.frac (404576142191) (549755813888) := by simp only [q11EdgeS005G012082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((404576142191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-145179671697 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G012082P01LogDown - (1 : Rat)) = N3.frac (-145179671697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((404576142191 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (954331956079 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G012082P01LogDown + (1 : Rat)) = N3.frac (954331956079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-145179671697 : Int) * 549755813888 * (954331956079 : Int) = (-145179671697 : Int) * 549755813888 * (954331956079 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G012082P01LogDown - (1 : Rat)) / (q11EdgeS005G012082P01LogDown + (1 : Rat))) = N3.frac (-145179671697) (954331956079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G012082P01LogDown = ((q11EdgeS005G012082P01LogDown - (1 : Rat)) / (q11EdgeS005G012082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G012082P01LogDown = N3.frac (-145179671697) (954331956079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-145179671697 : Int) * 954331956079 = (-145179671697 : Int) * 954331956079 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G012082P01LogDown = q11EdgeS005G012082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G012082P01LogH0 : Rat := ((243130652661183557925852898334585425402182227934590046296905607807602254555955002768301280827421554985330364019782897201292 : Rat) / 241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385)
def q11EdgeS005G012082P01LogH1 : Rat := ((268624437573811893737441376696957515497745074079143192756375463316735301236044716663360928073531169 : Rat) / 794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955)
def q11EdgeS005G012082P01LogH2 : Rat := ((59147640556860110185993856810690110142377094196394212392612673797893277792 : Rat) / 290842272119430620803042845428709809941678934005295525819591983369756015585)
def q11EdgeS005G012082P01LogH3 : Rat := ((9291452909699128939136230963458479809765814484215 : Rat) / 63868775715372040705005460923951199618155430628237)
def q11EdgeS005G012082P01LogH4 : Rat := ((10207938539995712561334932 : Rat) / 90164198756963468120369859)
def q11EdgeS005G012082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P01LogP1 : Rat := ((21077137074048702859809 : Rat) / 910749482393570385054241)
def q11EdgeS005G012082P01LogP2 : Rat := ((444245707238238315180182568886285575107516481 : Rat) / 829464619680156372792278713298067527508512086081)
def q11EdgeS005G012082P01LogP3 : Rat := ((9363427666018058979731896989990041373477541409378316909276300012129 : Rat) / 755434473037482131955955442671973532316049179234533833297641515246119521)
def q11EdgeS005G012082P01LogP4 : Rat := ((197354248399602546580175570227820284075226482407296521130299541941467653381682943686623361 : Rat) / 688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561)
def q11EdgeS005G012082P01LogP5 : Rat := ((4159662545664279717682346830115295218866580062780400584209267627487028199876203259697139789182441773179367398049 : Rat) / 626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201)
def q11EdgeS005G012082P01LogP6 : Rat := ((87673777656752395456883081204218713988088959663169135694681281954100469186074268704706835420850006266275971713688953275224485547112641 : Rat) / 570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441)
theorem q11EdgeS005G012082P01LogH6_exact : hsum (q11EdgeS005G012082P01LogY ^ 2) 6 0 = q11EdgeS005G012082P01LogH6 := by
  have hBridge1 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge8 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G012082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G012082P01LogH5_exact : hsum (q11EdgeS005G012082P01LogY ^ 2) 5 1 = q11EdgeS005G012082P01LogH5 := by
  have hBridge1 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge8 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21077137074048702859809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 910749482393570385054241 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH6)) = q11EdgeS005G012082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 5 0 q11EdgeS005G012082P01LogH6 q11EdgeS005G012082P01LogH5 q11EdgeS005G012082P01LogH6_exact hBridge32
theorem q11EdgeS005G012082P01LogH4_exact : hsum (q11EdgeS005G012082P01LogY ^ 2) 4 2 = q11EdgeS005G012082P01LogH4 := by
  have hBridge1 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge8 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogH4 = N3.frac (10207938539995712561334932) (90164198756963468120369859) := by simp only [q11EdgeS005G012082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10018244306329274235596651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21077137074048702859809 : Int) * (1 : Int) * (10018244306329274235596651 : Int) = (21077137074048702859809 : Int) * 910749482393570385054241 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH5) = N3.frac (21077137074048702859809) (10018244306329274235596651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10018244306329274235596651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (90164198756963468120369859 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10018244306329274235596651 + (21077137074048702859809 : Int) * 9) * (90164198756963468120369859 : Int) = (10207938539995712561334932 : Int) * 9 * 10018244306329274235596651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH5)) = N3.frac (10207938539995712561334932) (90164198756963468120369859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90164198756963468120369859 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90164198756963468120369859 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10207938539995712561334932 : Int) * 90164198756963468120369859 = (10207938539995712561334932 : Int) * 90164198756963468120369859 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH5)) = q11EdgeS005G012082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 4 1 q11EdgeS005G012082P01LogH5 q11EdgeS005G012082P01LogH4 q11EdgeS005G012082P01LogH5_exact hBridge32
theorem q11EdgeS005G012082P01LogH3_exact : hsum (q11EdgeS005G012082P01LogY ^ 2) 3 3 = q11EdgeS005G012082P01LogH3 := by
  have hBridge1 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge8 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogH3 = N3.frac (9291452909699128939136230963458479809765814484215) (63868775715372040705005460923951199618155430628237) := by simp only [q11EdgeS005G012082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P01LogH4 = N3.frac (10207938539995712561334932) (90164198756963468120369859) := by simp only [q11EdgeS005G012082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (90164198756963468120369859 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9124110816481720100715065846278742802593632946891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21077137074048702859809 : Int) * (10207938539995712561334932 : Int) * (9124110816481720100715065846278742802593632946891 : Int) = (23906013316772691203023588168533858167454505332 : Int) * 910749482393570385054241 * 90164198756963468120369859 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH4) = N3.frac (23906013316772691203023588168533858167454505332) (9124110816481720100715065846278742802593632946891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9124110816481720100715065846278742802593632946891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (63868775715372040705005460923951199618155430628237 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9124110816481720100715065846278742802593632946891 + (23906013316772691203023588168533858167454505332 : Int) * 7) * (63868775715372040705005460923951199618155430628237 : Int) = (9291452909699128939136230963458479809765814484215 : Int) * 7 * 9124110816481720100715065846278742802593632946891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH4)) = N3.frac (9291452909699128939136230963458479809765814484215) (63868775715372040705005460923951199618155430628237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63868775715372040705005460923951199618155430628237 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63868775715372040705005460923951199618155430628237 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9291452909699128939136230963458479809765814484215 : Int) * 63868775715372040705005460923951199618155430628237 = (9291452909699128939136230963458479809765814484215 : Int) * 63868775715372040705005460923951199618155430628237 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH4)) = q11EdgeS005G012082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 3 2 q11EdgeS005G012082P01LogH4 q11EdgeS005G012082P01LogH3 q11EdgeS005G012082P01LogH4_exact hBridge32
theorem q11EdgeS005G012082P01LogH2_exact : hsum (q11EdgeS005G012082P01LogY ^ 2) 2 4 = q11EdgeS005G012082P01LogH2 := by
  have hBridge1 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge8 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogH2 = N3.frac (59147640556860110185993856810690110142377094196394212392612673797893277792) (290842272119430620803042845428709809941678934005295525819591983369756015585) := by simp only [q11EdgeS005G012082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P01LogH3 = N3.frac (9291452909699128939136230963458479809765814484215) (63868775715372040705005460923951199618155430628237) := by simp only [q11EdgeS005G012082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63868775715372040705005460923951199618155430628237 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58168454423886124160608569085741961988335786801059105163918396673951203117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21077137074048702859809 : Int) * (9291452909699128939136230963458479809765814484215 : Int) * (58168454423886124160608569085741961988335786801059105163918396673951203117 : Int) = (195837226594797205077057544989629630808261479067021445738855424788414935 : Int) * 910749482393570385054241 * 63868775715372040705005460923951199618155430628237 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH3) = N3.frac (195837226594797205077057544989629630808261479067021445738855424788414935) (58168454423886124160608569085741961988335786801059105163918396673951203117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58168454423886124160608569085741961988335786801059105163918396673951203117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (290842272119430620803042845428709809941678934005295525819591983369756015585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58168454423886124160608569085741961988335786801059105163918396673951203117 + (195837226594797205077057544989629630808261479067021445738855424788414935 : Int) * 5) * (290842272119430620803042845428709809941678934005295525819591983369756015585 : Int) = (59147640556860110185993856810690110142377094196394212392612673797893277792 : Int) * 5 * 58168454423886124160608569085741961988335786801059105163918396673951203117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH3)) = N3.frac (59147640556860110185993856810690110142377094196394212392612673797893277792) (290842272119430620803042845428709809941678934005295525819591983369756015585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (290842272119430620803042845428709809941678934005295525819591983369756015585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (290842272119430620803042845428709809941678934005295525819591983369756015585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59147640556860110185993856810690110142377094196394212392612673797893277792 : Int) * 290842272119430620803042845428709809941678934005295525819591983369756015585 = (59147640556860110185993856810690110142377094196394212392612673797893277792 : Int) * 290842272119430620803042845428709809941678934005295525819591983369756015585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH3)) = q11EdgeS005G012082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 2 3 q11EdgeS005G012082P01LogH3 q11EdgeS005G012082P01LogH2 q11EdgeS005G012082P01LogH3_exact hBridge32
theorem q11EdgeS005G012082P01LogH1_exact : hsum (q11EdgeS005G012082P01LogY ^ 2) 1 5 = q11EdgeS005G012082P01LogH1 := by
  have hBridge1 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge8 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogH1 = N3.frac (268624437573811893737441376696957515497745074079143192756375463316735301236044716663360928073531169) (794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955) := by simp only [q11EdgeS005G012082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P01LogH2 = N3.frac (59147640556860110185993856810690110142377094196394212392612673797893277792) (290842272119430620803042845428709809941678934005295525819591983369756015585) := by simp only [q11EdgeS005G012082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (290842272119430620803042845428709809941678934005295525819591983369756015585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (264884448790941385059404346590276145482553196286557139801011383500333397714151638149813386266345985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21077137074048702859809 : Int) * (59147640556860110185993856810690110142377094196394212392612673797893277792 : Int) * (264884448790941385059404346590276145482553196286557139801011383500333397714151638149813386266345985 : Int) = (1246662927623502892679010035560456671730625930862017651788026605467301173964359504515847269061728 : Int) * 910749482393570385054241 * 290842272119430620803042845428709809941678934005295525819591983369756015585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH2) = N3.frac (1246662927623502892679010035560456671730625930862017651788026605467301173964359504515847269061728) (264884448790941385059404346590276145482553196286557139801011383500333397714151638149813386266345985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (264884448790941385059404346590276145482553196286557139801011383500333397714151638149813386266345985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 264884448790941385059404346590276145482553196286557139801011383500333397714151638149813386266345985 + (1246662927623502892679010035560456671730625930862017651788026605467301173964359504515847269061728 : Int) * 3) * (794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955 : Int) = (268624437573811893737441376696957515497745074079143192756375463316735301236044716663360928073531169 : Int) * 3 * 264884448790941385059404346590276145482553196286557139801011383500333397714151638149813386266345985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH2)) = N3.frac (268624437573811893737441376696957515497745074079143192756375463316735301236044716663360928073531169) (794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (268624437573811893737441376696957515497745074079143192756375463316735301236044716663360928073531169 : Int) * 794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955 = (268624437573811893737441376696957515497745074079143192756375463316735301236044716663360928073531169 : Int) * 794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH2)) = q11EdgeS005G012082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 1 4 q11EdgeS005G012082P01LogH2 q11EdgeS005G012082P01LogH1 q11EdgeS005G012082P01LogH2_exact hBridge32
theorem q11EdgeS005G012082P01LogH0_exact : hsum (q11EdgeS005G012082P01LogY ^ 2) 0 6 = q11EdgeS005G012082P01LogH0 := by
  have hBridge1 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge6 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge8 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G012082P01LogH0 = N3.frac (243130652661183557925852898334585425402182227934590046296905607807602254555955002768301280827421554985330364019782897201292) (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385) := by simp only [q11EdgeS005G012082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G012082P01LogH1 = N3.frac (268624437573811893737441376696957515497745074079143192756375463316735301236044716663360928073531169) (794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955) := by simp only [q11EdgeS005G012082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (21077137074048702859809 : Int) * (268624437573811893737441376696957515497745074079143192756375463316735301236044716663360928073531169 : Int) * (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 : Int) = (1887278030727490685106667631810491441774693381876167007132875452808246346935892834748936888264993997917064275655799628907 : Int) * 910749482393570385054241 * 794653346372824155178213039770828436447659588859671419403034150501000193142454914449440158799037955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH1) = N3.frac (1887278030727490685106667631810491441774693381876167007132875452808246346935892834748936888264993997917064275655799628907) (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 + (1887278030727490685106667631810491441774693381876167007132875452808246346935892834748936888264993997917064275655799628907 : Int) * 1) * (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 : Int) = (243130652661183557925852898334585425402182227934590046296905607807602254555955002768301280827421554985330364019782897201292 : Int) * 1 * 241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH1)) = N3.frac (243130652661183557925852898334585425402182227934590046296905607807602254555955002768301280827421554985330364019782897201292) (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (243130652661183557925852898334585425402182227934590046296905607807602254555955002768301280827421554985330364019782897201292 : Int) * 241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 = (243130652661183557925852898334585425402182227934590046296905607807602254555955002768301280827421554985330364019782897201292 : Int) * 241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G012082P01LogY ^ 2) * q11EdgeS005G012082P01LogH1)) = q11EdgeS005G012082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 0 5 q11EdgeS005G012082P01LogH1 q11EdgeS005G012082P01LogH0 q11EdgeS005G012082P01LogH1_exact hBridge32
theorem q11EdgeS005G012082P01LogP0_exact : (q11EdgeS005G012082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P01LogP0 := by
  have hBridge1 : q11EdgeS005G012082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G012082P01LogP1_exact : (q11EdgeS005G012082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P01LogP1 := by
  have hBridge1 : q11EdgeS005G012082P01LogP1 = N3.frac (21077137074048702859809) (910749482393570385054241) := by simp only [q11EdgeS005G012082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge10 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (21077137074048702859809 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 1 * 910749482393570385054241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P01LogP0 * (q11EdgeS005G012082P01LogY ^ 2)) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21077137074048702859809 : Int) * 910749482393570385054241 = (21077137074048702859809 : Int) * 910749482393570385054241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P01LogP0 * (q11EdgeS005G012082P01LogY ^ 2)) = q11EdgeS005G012082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 0 q11EdgeS005G012082P01LogP0 q11EdgeS005G012082P01LogP1 q11EdgeS005G012082P01LogP0_exact hBridge19
theorem q11EdgeS005G012082P01LogP2_exact : (q11EdgeS005G012082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P01LogP2 := by
  have hBridge1 : q11EdgeS005G012082P01LogP2 = N3.frac (444245707238238315180182568886285575107516481) (829464619680156372792278713298067527508512086081) := by simp only [q11EdgeS005G012082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P01LogP1 = N3.frac (21077137074048702859809) (910749482393570385054241) := by simp only [q11EdgeS005G012082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge10 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge9.trans hBridge8
  have hInt11 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (829464619680156372792278713298067527508512086081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21077137074048702859809 : Int) * (21077137074048702859809 : Int) * (829464619680156372792278713298067527508512086081 : Int) = (444245707238238315180182568886285575107516481 : Int) * 910749482393570385054241 * 910749482393570385054241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P01LogP1 * (q11EdgeS005G012082P01LogY ^ 2)) = N3.frac (444245707238238315180182568886285575107516481) (829464619680156372792278713298067527508512086081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (829464619680156372792278713298067527508512086081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (829464619680156372792278713298067527508512086081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (444245707238238315180182568886285575107516481 : Int) * 829464619680156372792278713298067527508512086081 = (444245707238238315180182568886285575107516481 : Int) * 829464619680156372792278713298067527508512086081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P01LogP1 * (q11EdgeS005G012082P01LogY ^ 2)) = q11EdgeS005G012082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 1 q11EdgeS005G012082P01LogP1 q11EdgeS005G012082P01LogP2 q11EdgeS005G012082P01LogP1_exact hBridge19
theorem q11EdgeS005G012082P01LogP3_exact : (q11EdgeS005G012082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P01LogP3 := by
  have hBridge1 : q11EdgeS005G012082P01LogP3 = N3.frac (9363427666018058979731896989990041373477541409378316909276300012129) (755434473037482131955955442671973532316049179234533833297641515246119521) := by simp only [q11EdgeS005G012082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P01LogP2 = N3.frac (444245707238238315180182568886285575107516481) (829464619680156372792278713298067527508512086081) := by simp only [q11EdgeS005G012082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge10 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge9.trans hBridge8
  have hInt11 : (829464619680156372792278713298067527508512086081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (755434473037482131955955442671973532316049179234533833297641515246119521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (444245707238238315180182568886285575107516481 : Int) * (21077137074048702859809 : Int) * (755434473037482131955955442671973532316049179234533833297641515246119521 : Int) = (9363427666018058979731896989990041373477541409378316909276300012129 : Int) * 829464619680156372792278713298067527508512086081 * 910749482393570385054241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P01LogP2 * (q11EdgeS005G012082P01LogY ^ 2)) = N3.frac (9363427666018058979731896989990041373477541409378316909276300012129) (755434473037482131955955442671973532316049179234533833297641515246119521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (755434473037482131955955442671973532316049179234533833297641515246119521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (755434473037482131955955442671973532316049179234533833297641515246119521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9363427666018058979731896989990041373477541409378316909276300012129 : Int) * 755434473037482131955955442671973532316049179234533833297641515246119521 = (9363427666018058979731896989990041373477541409378316909276300012129 : Int) * 755434473037482131955955442671973532316049179234533833297641515246119521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P01LogP2 * (q11EdgeS005G012082P01LogY ^ 2)) = q11EdgeS005G012082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 2 q11EdgeS005G012082P01LogP2 q11EdgeS005G012082P01LogP3 q11EdgeS005G012082P01LogP2_exact hBridge19
theorem q11EdgeS005G012082P01LogP4_exact : (q11EdgeS005G012082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P01LogP4 := by
  have hBridge1 : q11EdgeS005G012082P01LogP4 = N3.frac (197354248399602546580175570227820284075226482407296521130299541941467653381682943686623361) (688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561) := by simp only [q11EdgeS005G012082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P01LogP3 = N3.frac (9363427666018058979731896989990041373477541409378316909276300012129) (755434473037482131955955442671973532316049179234533833297641515246119521) := by simp only [q11EdgeS005G012082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge10 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge9.trans hBridge8
  have hInt11 : (755434473037482131955955442671973532316049179234533833297641515246119521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9363427666018058979731896989990041373477541409378316909276300012129 : Int) * (21077137074048702859809 : Int) * (688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561 : Int) = (197354248399602546580175570227820284075226482407296521130299541941467653381682943686623361 : Int) * 755434473037482131955955442671973532316049179234533833297641515246119521 * 910749482393570385054241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P01LogP3 * (q11EdgeS005G012082P01LogY ^ 2)) = N3.frac (197354248399602546580175570227820284075226482407296521130299541941467653381682943686623361) (688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (197354248399602546580175570227820284075226482407296521130299541941467653381682943686623361 : Int) * 688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561 = (197354248399602546580175570227820284075226482407296521130299541941467653381682943686623361 : Int) * 688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P01LogP3 * (q11EdgeS005G012082P01LogY ^ 2)) = q11EdgeS005G012082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 3 q11EdgeS005G012082P01LogP3 q11EdgeS005G012082P01LogP4 q11EdgeS005G012082P01LogP3_exact hBridge19
theorem q11EdgeS005G012082P01LogP5_exact : (q11EdgeS005G012082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P01LogP5 := by
  have hBridge1 : q11EdgeS005G012082P01LogP5 = N3.frac (4159662545664279717682346830115295218866580062780400584209267627487028199876203259697139789182441773179367398049) (626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201) := by simp only [q11EdgeS005G012082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P01LogP4 = N3.frac (197354248399602546580175570227820284075226482407296521130299541941467653381682943686623361) (688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561) := by simp only [q11EdgeS005G012082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge10 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge9.trans hBridge8
  have hInt11 : (688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (197354248399602546580175570227820284075226482407296521130299541941467653381682943686623361 : Int) * (21077137074048702859809 : Int) * (626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201 : Int) = (4159662545664279717682346830115295218866580062780400584209267627487028199876203259697139789182441773179367398049 : Int) * 688011555301146454699751549585132845409229081263784778703925671429437396660134125064450353938561 * 910749482393570385054241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P01LogP4 * (q11EdgeS005G012082P01LogY ^ 2)) = N3.frac (4159662545664279717682346830115295218866580062780400584209267627487028199876203259697139789182441773179367398049) (626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4159662545664279717682346830115295218866580062780400584209267627487028199876203259697139789182441773179367398049 : Int) * 626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201 = (4159662545664279717682346830115295218866580062780400584209267627487028199876203259697139789182441773179367398049 : Int) * 626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P01LogP4 * (q11EdgeS005G012082P01LogY ^ 2)) = q11EdgeS005G012082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 4 q11EdgeS005G012082P01LogP4 q11EdgeS005G012082P01LogP5 q11EdgeS005G012082P01LogP4_exact hBridge19
theorem q11EdgeS005G012082P01LogP6_exact : (q11EdgeS005G012082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P01LogP6 := by
  have hBridge1 : q11EdgeS005G012082P01LogP6 = N3.frac (87673777656752395456883081204218713988088959663169135694681281954100469186074268704706835420850006266275971713688953275224485547112641) (570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441) := by simp only [q11EdgeS005G012082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G012082P01LogP5 = N3.frac (4159662545664279717682346830115295218866580062780400584209267627487028199876203259697139789182441773179367398049) (626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201) := by simp only [q11EdgeS005G012082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge8 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge10 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge9.trans hBridge8
  have hInt11 : (626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4159662545664279717682346830115295218866580062780400584209267627487028199876203259697139789182441773179367398049 : Int) * (21077137074048702859809 : Int) * (570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441 : Int) = (87673777656752395456883081204218713988088959663169135694681281954100469186074268704706835420850006266275971713688953275224485547112641 : Int) * 626606167871314460365574625202012815481578011825230855298110993129335086257192493333902192049757301266008570763966487201 * 910749482393570385054241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G012082P01LogP5 * (q11EdgeS005G012082P01LogY ^ 2)) = N3.frac (87673777656752395456883081204218713988088959663169135694681281954100469186074268704706835420850006266275971713688953275224485547112641) (570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (87673777656752395456883081204218713988088959663169135694681281954100469186074268704706835420850006266275971713688953275224485547112641 : Int) * 570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441 = (87673777656752395456883081204218713988088959663169135694681281954100469186074268704706835420850006266275971713688953275224485547112641 : Int) * 570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G012082P01LogP5 * (q11EdgeS005G012082P01LogY ^ 2)) = q11EdgeS005G012082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01LogY ^ 2) 5 q11EdgeS005G012082P01LogP5 q11EdgeS005G012082P01LogP6 q11EdgeS005G012082P01LogP5_exact hBridge19
def q11EdgeS005G012082P01LogPositive : QI := ⟨((424975463251 : Rat) / 1099511627776), ((212487731679 : Rat) / 549755813888)⟩
theorem q11EdgeS005G012082P01LogPositive_exact : logPos q11EdgeS005G012082P01LogArgument q11EdgeS005G012082P01LogK = q11EdgeS005G012082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G012082P01LogArgument q11EdgeS005G012082P01LogK q11EdgeS005G012082P01LogDown q11EdgeS005G012082P01LogUp q11EdgeS005G012082P01LogY q11EdgeS005G012082P01LogH0 q11EdgeS005G012082P01LogP6 q11EdgeS005G012082P01LogPositive
    q11EdgeS005G012082P01LogDown_exact q11EdgeS005G012082P01LogUp_exact q11EdgeS005G012082P01LogY_exact q11EdgeS005G012082P01LogH0_exact q11EdgeS005G012082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P01LogDown = N3.frac (404576142191) (549755813888) := by simp only [q11EdgeS005G012082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P01LogUp = N3.frac (809152284383) (1099511627776) := by simp only [q11EdgeS005G012082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P01LogY = N3.frac (-145179671697) (954331956079) := by simp only [q11EdgeS005G012082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G012082P01LogH0 = N3.frac (243130652661183557925852898334585425402182227934590046296905607807602254555955002768301280827421554985330364019782897201292) (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385) := by simp only [q11EdgeS005G012082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P01LogP6 = N3.frac (87673777656752395456883081204218713988088959663169135694681281954100469186074268704706835420850006266275971713688953275224485547112641) (570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441) := by simp only [q11EdgeS005G012082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (404576142191 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G012082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (954331956079 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-145179671697 : Int) * 1 < (0 : Int) * 954331956079 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G012082P01LogY) = N3.frac (145179671697) (954331956079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-145179671697) (954331956079))
  have hInt18 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-145179671697 : Int) * (243130652661183557925852898334585425402182227934590046296905607807602254555955002768301280827421554985330364019782897201292 : Int) * (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 : Int) = (-35297628332827968315129706048931030120489900038911805311668786728505935257190569818206706108909661867791495899477582228899072684232524 : Int) * 954331956079 * 241243374630456067240746230702774933960407534552713879289772732354794008209019109933552343939156560987413299744127097572385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0) = N3.frac (-35297628332827968315129706048931030120489900038911805311668786728505935257190569818206706108909661867791495899477582228899072684232524) (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-35297628332827968315129706048931030120489900038911805311668786728505935257190569818206706108909661867791495899477582228899072684232524 : Int) * (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 : Int) = (-70595256665655936630259412097862060240979800077823610623337573457011870514381139636413412217819323735582991798955164457798145368465048 : Int) * 1 * 230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) = N3.frac (-70595256665655936630259412097862060240979800077823610623337573457011870514381139636413412217819323735582991798955164457798145368465048) (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (544619346980763934298627364688989570463978441148073281967540210874976953798170728774445130187461029945238225186881791251722419702740459563088913449320881839 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (145179671697 : Int) * (87673777656752395456883081204218713988088959663169135694681281954100469186074268704706835420850006266275971713688953275224485547112641 : Int) * (544619346980763934298627364688989570463978441148073281967540210874976953798170728774445130187461029945238225186881791251722419702740459563088913449320881839 : Int) = (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777 : Int) * 954331956079 * 570681243053418318203532228308731730688884774622019871639298475944016668974032985148719597482191177662026359045637688870513985263603448617269441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) = N3.frac (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777) (544619346980763934298627364688989570463978441148073281967540210874976953798170728774445130187461029945238225186881791251722419702740459563088913449320881839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (954331956079 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-145179671697 : Int) * (-145179671697 : Int) * (910749482393570385054241 : Int) = (21077137074048702859809 : Int) * 954331956079 * 954331956079 := by decide +kernel
  have hBridge37 : (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) = N3.frac (21077137074048702859809) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G012082P01LogY ^ 2) = (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogY) := pow_two q11EdgeS005G012082P01LogY
  have hBridge39 : (q11EdgeS005G012082P01LogY ^ 2) = N3.frac (21077137074048702859809) (910749482393570385054241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 910749482393570385054241 - (21077137074048702859809 : Int) * 1) * (910749482393570385054241 : Int) = (889672345319521682194432 : Int) * 1 * 910749482393570385054241 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2)) = N3.frac (889672345319521682194432) (910749482393570385054241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (544619346980763934298627364688989570463978441148073281967540210874976953798170728774445130187461029945238225186881791251722419702740459563088913449320881839 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (910749482393570385054241 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (532015423672101626374999443789185922570014045595623550500282479151770536298029637413120932318397241659632494924672062856650965810842902216278802113367113728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (889672345319521682194432 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777 : Int) * 910749482393570385054241 * (532015423672101626374999443789185922570014045595623550500282479151770536298029637413120932318397241659632494924672062856650965810842902216278802113367113728 : Int) = (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777 : Int) * 544619346980763934298627364688989570463978441148073281967540210874976953798170728774445130187461029945238225186881791251722419702740459563088913449320881839 * (889672345319521682194432 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))) = N3.frac (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777) (532015423672101626374999443789185922570014045595623550500282479151770536298029637413120932318397241659632494924672062856650965810842902216278802113367113728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (532015423672101626374999443789185922570014045595623550500282479151770536298029637413120932318397241659632494924672062856650965810842902216278802113367113728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777 : Int) * (266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864 : Int) = (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777 : Int) * 1 * 532015423672101626374999443789185922570014045595623550500282479151770536298029637413120932318397241659632494924672062856650965810842902216278802113367113728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2)))) = N3.frac (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777) (266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G012082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G012082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G012082P01LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G012082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((809152284383 : Int) * 549755813888 - (404576142191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G012082P01LogUp - q11EdgeS005G012082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (809152284382 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (404576142191 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (809152284382 : Int) = (1 : Int) * 1099511627776 * (404576142191 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P01LogUp - q11EdgeS005G012082P01LogDown) / q11EdgeS005G012082P01LogDown) = N3.frac (1) (809152284382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-70595256665655936630259412097862060240979800077823610623337573457011870514381139636413412217819323735582991798955164457798145368465048 : Int) * 266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864 - (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777 : Int) * 230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415) * (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) = (-31403323787984309983693769674559222589463969727678714894594613846015171788544539428272035332318751522504060430452688887324893865254935655430946286689635490513 : Int) * 230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 * 266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) = N3.frac (-31403323787984309983693769674559222589463969727678714894594613846015171788544539428272035332318751522504060430452688887324893865254935655430946286689635490513) (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G012082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-31403323787984309983693769674559222589463969727678714894594613846015171788544539428272035332318751522504060430452688887324893865254935655430946286689635490513 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640) * (9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 : Int) = (3775018402725666085220228928163382303054156637405848329416086278306261121554629458656256603468765045897317764208959314303160942183993209735693417730672368681088942696228863 : Int) * 102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) + ((q11EdgeS005G012082P01LogK : Rat) * L2.lo)) = N3.frac (3775018402725666085220228928163382303054156637405848329416086278306261121554629458656256603468765045897317764208959314303160942183993209735693417730672368681088942696228863) (9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-70595256665655936630259412097862060240979800077823610623337573457011870514381139636413412217819323735582991798955164457798145368465048 : Int) * 266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864 + (12728450256643086727648600048142264308174296732329170822737072543147396739387927134808699805030814738418338336193020717272663695705534646658621777 : Int) * 230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415) * (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) = (-31403323778183403286078592894269800552394426210384506410701152312507625930321043938943331438516052672630333081870568368456267912954984609737684608762496722223 : Int) * 230226261602182142417734902558225409579725768789701216760621098927507097687221990672778548104590661008544794043232763218643069343278415 * 266007711836050813187499721894592961285007022797811775250141239575885268149014818706560466159198620829816247462336031428325482905421451108139401056683556864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) = N3.frac (-31403323778183403286078592894269800552394426210384506410701152312507625930321043938943331438516052672630333081870568368456267912954984609737684608762496722223) (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (809152284382 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-31403323778183403286078592894269800552394426210384506410701152312507625930321043938943331438516052672630333081870568368456267912954984609737684608762496722223 : Int) * 809152284382 + (1 : Int) * 102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640) * (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) = (-31403323778056835060253093647688119172953104627032042118656323611375046771211767310543395990576007757230706883278731918284525150953092298655900162061989094703 : Int) * 102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 * 809152284382 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) + ((q11EdgeS005G012082P01LogUp - q11EdgeS005G012082P01LogDown) / q11EdgeS005G012082P01LogDown)) = N3.frac (-31403323778056835060253093647688119172953104627032042118656323611375046771211767310543395990576007757230706883278731918284525150953092298655900162061989094703) (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G012082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-31403323778056835060253093647688119172953104627032042118656323611375046771211767310543395990576007757230706883278731918284525150953092298655900162061989094703 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640) * (9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 : Int) = (3775018403672423871355243366404194888845558738309940266102889899447435681224512852417448464619517539800990871989916387329803547925002228526410679573994517432026754491160577 : Int) * 102412969056879563077187392929418290094727703777157533471304377236715828237370705202025779471291469019479255272999372099905310918587258676633669406823169392640 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) + ((q11EdgeS005G012082P01LogUp - q11EdgeS005G012082P01LogDown) / q11EdgeS005G012082P01LogDown)) + ((q11EdgeS005G012082P01LogK : Rat) * L2.hi)) = N3.frac (3775018403672423871355243366404194888845558738309940266102889899447435681224512852417448464619517539800990871989916387329803547925002228526410679573994517432026754491160577) (9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (424975463251 : Int) * 9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 ≤ (3775018402725666085220228928163382303054156637405848329416086278306261121554629458656256603468765045897317764208959314303160942183993209735693417730672368681088942696228863 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (3775018402725666085220228928163382303054156637405848329416086278306261121554629458656256603468765045897317764208959314303160942183993209735693417730672368681088942696228863 : Int) * 1099511627776 < ((424975463251 : Int)+1) * 9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) + ((q11EdgeS005G012082P01LogK : Rat) * L2.lo))) = N3.frac (424975463251) 1099511627776 := root129_rdn_cert (424975463251 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((424975463358 : Int)-1) * 9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 < (3775018403672423871355243366404194888845558738309940266102889899447435681224512852417448464619517539800990871989916387329803547925002228526410679573994517432026754491160577 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (3775018403672423871355243366404194888845558738309940266102889899447435681224512852417448464619517539800990871989916387329803547925002228526410679573994517432026754491160577 : Int) * 1099511627776 ≤ (424975463358 : Int) * 9766861825645405109137286465589360246155519845691445681696355556174834083306379814341142603997370626399922873783051691046267597063756816542975369150464000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) + ((q11EdgeS005G012082P01LogUp - q11EdgeS005G012082P01LogDown) / q11EdgeS005G012082P01LogDown)) + ((q11EdgeS005G012082P01LogK : Rat) * L2.hi))) = N3.frac (424975463358) 1099511627776 := root129_rup_cert (424975463358 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G012082P01LogPositive.lo = N3.frac (424975463251) (1099511627776) := by simp only [q11EdgeS005G012082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G012082P01LogPositive.hi = N3.frac (212487731679) (549755813888) := by simp only [q11EdgeS005G012082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (424975463251 : Int) * 1099511627776 = (424975463251 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) + ((q11EdgeS005G012082P01LogK : Rat) * L2.lo))) = q11EdgeS005G012082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (424975463358 : Int) * 549755813888 = (212487731679 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G012082P01LogY * q11EdgeS005G012082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G012082P01LogY) * q11EdgeS005G012082P01LogP6) / ((1 : Rat) - (q11EdgeS005G012082P01LogY ^ 2))))) + ((q11EdgeS005G012082P01LogUp - q11EdgeS005G012082P01LogDown) / q11EdgeS005G012082P01LogDown)) + ((q11EdgeS005G012082P01LogK : Rat) * L2.hi))) = q11EdgeS005G012082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G012082P01LogValue : QI := ⟨((424975463251 : Rat) / 1099511627776), ((212487731679 : Rat) / 549755813888)⟩
theorem q11EdgeS005G012082P01LogValue_exact : logI q11EdgeS005G012082P01LogArgument = q11EdgeS005G012082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G012082P01LogArgument q11EdgeS005G012082P01LogK q11EdgeS005G012082P01LogPositive q11EdgeS005G012082P01LogValue q11EdgeS005G012082P01LogK_exact q11EdgeS005G012082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P01LogArgument = N3.frac (235706202356870542567931611604414467573649) (160143965006541049623742460727304506250000) := by simp only [q11EdgeS005G012082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (160143965006541049623742460727304506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 160143965006541049623742460727304506250000 < (235706202356870542567931611604414467573649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G012082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P01LogPositive.lo = N3.frac (424975463251) (1099511627776) := by simp only [q11EdgeS005G012082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G012082P01LogPositive.hi = N3.frac (212487731679) (549755813888) := by simp only [q11EdgeS005G012082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G012082P01LogValue.lo = N3.frac (424975463251) (1099511627776) := by simp only [q11EdgeS005G012082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G012082P01LogValue.hi = N3.frac (212487731679) (549755813888) := by simp only [q11EdgeS005G012082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (424975463251 : Int) * 1099511627776 = (424975463251 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G012082P01LogPositive.lo = q11EdgeS005G012082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (212487731679 : Int) * 549755813888 = (212487731679 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G012082P01LogPositive.hi = q11EdgeS005G012082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G012082P01AtanMagnitude : Rat := ((189294258223909696343 : Rat) / 447072573706250000000)
def q11EdgeS005G012082P01AtanReduced : Rat := ((189294258223909696343 : Rat) / 447072573706250000000)
def q11EdgeS005G012082P01AtanRatio : Rat := ((-68484057258430607314 : Rat) / 1083439405636409696343)
def q11EdgeS005G012082P01AtanDown : Rat := ((-69499980231 : Rat) / 1099511627776)
def q11EdgeS005G012082P01AtanUp : Rat := ((-34749990115 : Rat) / 549755813888)
def q11EdgeS005G012082P01AtanIndex : Nat := 2
theorem q11EdgeS005G012082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G012082P01AtanArgument = q11EdgeS005G012082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G012082P01AtanArgument = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 447072573706250000000 ≤ (189294258223909696343 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G012082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P01AtanMagnitude = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (189294258223909696343 : Int) * 447072573706250000000 = (189294258223909696343 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P01AtanArgument = q11EdgeS005G012082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G012082P01AtanMagnitude = q11EdgeS005G012082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G012082P01AtanMagnitude = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (189294258223909696343 : Int) * 1 ≤ (1 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G012082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G012082P01AtanReduced = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (189294258223909696343 : Int) * 447072573706250000000 = (189294258223909696343 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P01AtanMagnitude = q11EdgeS005G012082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G012082P01AtanIndex_exact : atIdx q11EdgeS005G012082P01AtanReduced = q11EdgeS005G012082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G012082P01AtanReduced = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 447072573706250000000 ≤ (189294258223909696343 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 447072573706250000000 ≤ (189294258223909696343 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G012082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (189294258223909696343 : Int) * 8 < (5 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G012082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G012082P01AtanIndex]
theorem q11EdgeS005G012082P01AtanRatio_exact : (q11EdgeS005G012082P01AtanReduced - (q11EdgeS005G012082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G012082P01AtanReduced * ((q11EdgeS005G012082P01AtanIndex : Rat) / 4)) = q11EdgeS005G012082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G012082P01AtanReduced = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G012082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G012082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G012082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G012082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((189294258223909696343 : Int) * 2 - (1 : Int) * 447072573706250000000) * (447072573706250000000 : Int) = (-34242028629215303657 : Int) * 447072573706250000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G012082P01AtanReduced - ((q11EdgeS005G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-34242028629215303657) (447072573706250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189294258223909696343 : Int) * (1 : Int) * (894145147412500000000 : Int) = (189294258223909696343 : Int) * 447072573706250000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G012082P01AtanReduced * ((q11EdgeS005G012082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (189294258223909696343) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 894145147412500000000 + (189294258223909696343 : Int) * 1) * (894145147412500000000 : Int) = (1083439405636409696343 : Int) * 1 * 894145147412500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G012082P01AtanReduced * ((q11EdgeS005G012082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1083439405636409696343) (894145147412500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (447072573706250000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (894145147412500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1083439405636409696343 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1083439405636409696343 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-34242028629215303657 : Int) * 894145147412500000000 * (1083439405636409696343 : Int) = (-68484057258430607314 : Int) * 447072573706250000000 * (1083439405636409696343 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G012082P01AtanReduced - ((q11EdgeS005G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P01AtanReduced * ((q11EdgeS005G012082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-68484057258430607314) (1083439405636409696343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G012082P01AtanRatio = N3.frac (-68484057258430607314) (1083439405636409696343) := by simp only [q11EdgeS005G012082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1083439405636409696343 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1083439405636409696343 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-68484057258430607314 : Int) * 1083439405636409696343 = (-68484057258430607314 : Int) * 1083439405636409696343 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G012082P01AtanReduced - ((q11EdgeS005G012082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G012082P01AtanReduced * ((q11EdgeS005G012082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G012082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G012082P01AtanDown_exact : rdn q11EdgeS005G012082P01AtanRatio = q11EdgeS005G012082P01AtanDown := by
  have hBridge1 : q11EdgeS005G012082P01AtanRatio = N3.frac (-68484057258430607314) (1083439405636409696343) := by simp only [q11EdgeS005G012082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1083439405636409696343 : Nat) := by decide +kernel
  have hInt3 : (-69499980231 : Int) * 1083439405636409696343 ≤ (-68484057258430607314 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-68484057258430607314 : Int) * 1099511627776 < ((-69499980231 : Int)+1) * 1083439405636409696343 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G012082P01AtanRatio) = N3.frac (-69499980231) 1099511627776 := root129_rdn_cert (-69499980231 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-69499980231 : Int) * 1099511627776 = (-69499980231 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G012082P01AtanRatio) = q11EdgeS005G012082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G012082P01AtanUp_exact : rup q11EdgeS005G012082P01AtanRatio = q11EdgeS005G012082P01AtanUp := by
  have hBridge1 : q11EdgeS005G012082P01AtanRatio = N3.frac (-68484057258430607314) (1083439405636409696343) := by simp only [q11EdgeS005G012082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1083439405636409696343 : Nat) := by decide +kernel
  have hInt3 : ((-69499980230 : Int)-1) * 1083439405636409696343 < (-68484057258430607314 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-68484057258430607314 : Int) * 1099511627776 ≤ (-69499980230 : Int) * 1083439405636409696343 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G012082P01AtanRatio) = N3.frac (-69499980230) 1099511627776 := root129_rup_cert (-69499980230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G012082P01AtanUp = N3.frac (-34749990115) (549755813888) := by simp only [q11EdgeS005G012082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-69499980230 : Int) * 549755813888 = (-34749990115 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G012082P01AtanRatio) = q11EdgeS005G012082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G012082P01AtanH0 : Rat := ((90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287 : Rat) / (35 * 2 ^ 400))
def q11EdgeS005G012082P01AtanH1 : Rat := ((74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179 : Rat) / (105 * 2 ^ 320))
def q11EdgeS005G012082P01AtanH2 : Rat := ((12332741712743411728788088382111033108849304493128682544084146806034048807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS005G012082P01AtanH3 : Rat := ((1456974720700350601691103133203013284339040259925 : Rat) / (7 * 2 ^ 160))
def q11EdgeS005G012082P01AtanH4 : Rat := ((1204973799135630582222517 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G012082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G012082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G012082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G012082P01AtanP1 : Rat := ((4830247252109390813361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G012082P01AtanP2 : Rat := ((23331288516510320855273996617991781136116321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G012082P01AtanP3 : Rat := ((112695892245045362568406734946821598247866581607492753006896964881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G012082P01AtanP4 : Rat := ((544349023840646368476519418028876547808708728386321710666533116766928294443054842575041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G012082P01AtanP5 : Rat := ((2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G012082P01AtanP6 : Rat := ((12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G012082P01AtanH6_exact : hsum (-q11EdgeS005G012082P01AtanDown ^ 2) 6 0 = q11EdgeS005G012082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge8 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (-4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G012082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G012082P01AtanH5_exact : hsum (-q11EdgeS005G012082P01AtanDown ^ 2) 5 1 = q11EdgeS005G012082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge8 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (-4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G012082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4830247252109390813361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH6)) = q11EdgeS005G012082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P01AtanDown ^ 2) 5 0 q11EdgeS005G012082P01AtanH6 q11EdgeS005G012082P01AtanH5 q11EdgeS005G012082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a0e272b82cf383e : q11EdgeS005G012082P01AtanH4 = N3.frac (1204973799135630582222517) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanH4_exact : hsum (-q11EdgeS005G012082P01AtanDown ^ 2) 4 2 = q11EdgeS005G012082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge8 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (-4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P01AtanH4 = N3.frac (1204973799135630582222517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a0e272b82cf383e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G012082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4830247252109390813361 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-439113386555399164851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH5) = N3.frac (-439113386555399164851) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-439113386555399164851 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1204973799135630582222517 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH5)) = N3.frac (1204973799135630582222517) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1204973799135630582222517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1204973799135630582222517 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH5)) = q11EdgeS005G012082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P01AtanDown ^ 2) 4 1 q11EdgeS005G012082P01AtanH5 q11EdgeS005G012082P01AtanH4 q11EdgeS005G012082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f68ef0fe80e27e2e : q11EdgeS005G012082P01AtanH3 = N3.frac (1456974720700350601691103133203013284339040259925) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanH3_exact : hsum (-q11EdgeS005G012082P01AtanDown ^ 2) 3 3 = q11EdgeS005G012082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge8 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (-4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P01AtanH3 = N3.frac (1456974720700350601691103133203013284339040259925) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f68ef0fe80e27e2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P01AtanH4 = N3.frac (1204973799135630582222517) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a0e272b82cf383e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4830247252109390813361 : Int) * (1204973799135630582222517 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-646702375793188073225957073324247902413183293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH4) = N3.frac (-646702375793188073225957073324247902413183293) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-646702375793188073225957073324247902413183293 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1456974720700350601691103133203013284339040259925 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH4)) = N3.frac (1456974720700350601691103133203013284339040259925) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1456974720700350601691103133203013284339040259925 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1456974720700350601691103133203013284339040259925 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH4)) = q11EdgeS005G012082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P01AtanDown ^ 2) 3 2 q11EdgeS005G012082P01AtanH4 q11EdgeS005G012082P01AtanH3 q11EdgeS005G012082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_041d71268ee71e43 : q11EdgeS005G012082P01AtanH2 = N3.frac (12332741712743411728788088382111033108849304493128682544084146806034048807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanH2_exact : hsum (-q11EdgeS005G012082P01AtanDown ^ 2) 2 4 = q11EdgeS005G012082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge8 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (-4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P01AtanH2 = N3.frac (12332741712743411728788088382111033108849304493128682544084146806034048807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_041d71268ee71e43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P01AtanH3 = N3.frac (1456974720700350601691103133203013284339040259925) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f68ef0fe80e27e2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-4830247252109390813361 : Int) * (1456974720700350601691103133203013284339040259925 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-7037548141055715658998824617879300388616557000130032553419320602857925 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH3) = N3.frac (-7037548141055715658998824617879300388616557000130032553419320602857925) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-7037548141055715658998824617879300388616557000130032553419320602857925 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12332741712743411728788088382111033108849304493128682544084146806034048807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH3)) = N3.frac (12332741712743411728788088382111033108849304493128682544084146806034048807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12332741712743411728788088382111033108849304493128682544084146806034048807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12332741712743411728788088382111033108849304493128682544084146806034048807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH3)) = q11EdgeS005G012082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P01AtanDown ^ 2) 2 3 q11EdgeS005G012082P01AtanH3 q11EdgeS005G012082P01AtanH2 q11EdgeS005G012082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c56c1b71f341983 : q11EdgeS005G012082P01AtanH1 = N3.frac (74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanH1_exact : hsum (-q11EdgeS005G012082P01AtanDown ^ 2) 1 5 = q11EdgeS005G012082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge8 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (-4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P01AtanH1 = N3.frac (74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c56c1b71f341983
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P01AtanH2 = N3.frac (12332741712743411728788088382111033108849304493128682544084146806034048807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_041d71268ee71e43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4830247252109390813361 : Int) * (12332741712743411728788088382111033108849304493128682544084146806034048807 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-59570191768953726531011367225731179759827850384035097606225317385746268826383423265657701710327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH2) = N3.frac (-59570191768953726531011367225731179759827850384035097606225317385746268826383423265657701710327) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-59570191768953726531011367225731179759827850384035097606225317385746268826383423265657701710327 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH2)) = N3.frac (74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH2)) = q11EdgeS005G012082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P01AtanDown ^ 2) 1 4 q11EdgeS005G012082P01AtanH2 q11EdgeS005G012082P01AtanH1 q11EdgeS005G012082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a980b2f891bd0be1 : q11EdgeS005G012082P01AtanH0 = N3.frac (90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanH0_exact : hsum (-q11EdgeS005G012082P01AtanDown ^ 2) 0 6 = q11EdgeS005G012082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge8 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (-4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G012082P01AtanH0 = N3.frac (90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a980b2f891bd0be1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G012082P01AtanH1 = N3.frac (74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c56c1b71f341983
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4830247252109390813361 : Int) * (74580835681924991704232725614257130471815174731330741655327780321620451595843268981006699937649179 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-120081292204213398508627261865151570628089412346005304277897182179115510638753918663935292735975980923858673225694626873 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH1) = N3.frac (-120081292204213398508627261865151570628089412346005304277897182179115510638753918663935292735975980923858673225694626873) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-120081292204213398508627261865151570628089412346005304277897182179115510638753918663935292735975980923858673225694626873 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH1)) = N3.frac (90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G012082P01AtanDown ^ 2)) * q11EdgeS005G012082P01AtanH1)) = q11EdgeS005G012082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G012082P01AtanDown ^ 2) 0 5 q11EdgeS005G012082P01AtanH1 q11EdgeS005G012082P01AtanH0 q11EdgeS005G012082P01AtanH1_exact hBridge33
theorem q11EdgeS005G012082P01AtanP0_exact : (q11EdgeS005G012082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G012082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G012082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G012082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_938d23f63a197b95 : q11EdgeS005G012082P01AtanP1 = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanP1_exact : (q11EdgeS005G012082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G012082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G012082P01AtanP1 = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_938d23f63a197b95
  have hBridge2 : q11EdgeS005G012082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G012082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge10 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4830247252109390813361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P01AtanP0 * (q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4830247252109390813361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4830247252109390813361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P01AtanP0 * (q11EdgeS005G012082P01AtanDown ^ 2)) = q11EdgeS005G012082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01AtanDown ^ 2) 0 q11EdgeS005G012082P01AtanP0 q11EdgeS005G012082P01AtanP1 q11EdgeS005G012082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_045e9586649eb48e : q11EdgeS005G012082P01AtanP2 = N3.frac (23331288516510320855273996617991781136116321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanP2_exact : (q11EdgeS005G012082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G012082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G012082P01AtanP2 = N3.frac (23331288516510320855273996617991781136116321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_045e9586649eb48e
  have hBridge2 : q11EdgeS005G012082P01AtanP1 = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_938d23f63a197b95
  have hBridge3 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge10 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4830247252109390813361 : Int) * (4830247252109390813361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23331288516510320855273996617991781136116321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P01AtanP1 * (q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (23331288516510320855273996617991781136116321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23331288516510320855273996617991781136116321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23331288516510320855273996617991781136116321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P01AtanP1 * (q11EdgeS005G012082P01AtanDown ^ 2)) = q11EdgeS005G012082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01AtanDown ^ 2) 1 q11EdgeS005G012082P01AtanP1 q11EdgeS005G012082P01AtanP2 q11EdgeS005G012082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_245a74ebef908b72 : q11EdgeS005G012082P01AtanP3 = N3.frac (112695892245045362568406734946821598247866581607492753006896964881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanP3_exact : (q11EdgeS005G012082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G012082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G012082P01AtanP3 = N3.frac (112695892245045362568406734946821598247866581607492753006896964881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_245a74ebef908b72
  have hBridge2 : q11EdgeS005G012082P01AtanP2 = N3.frac (23331288516510320855273996617991781136116321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_045e9586649eb48e
  have hBridge3 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge10 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23331288516510320855273996617991781136116321 : Int) * (4830247252109390813361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (112695892245045362568406734946821598247866581607492753006896964881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P01AtanP2 * (q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (112695892245045362568406734946821598247866581607492753006896964881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112695892245045362568406734946821598247866581607492753006896964881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (112695892245045362568406734946821598247866581607492753006896964881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P01AtanP2 * (q11EdgeS005G012082P01AtanDown ^ 2)) = q11EdgeS005G012082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01AtanDown ^ 2) 2 q11EdgeS005G012082P01AtanP2 q11EdgeS005G012082P01AtanP3 q11EdgeS005G012082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c21ac96a55df9230 : q11EdgeS005G012082P01AtanP4 = N3.frac (544349023840646368476519418028876547808708728386321710666533116766928294443054842575041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanP4_exact : (q11EdgeS005G012082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G012082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G012082P01AtanP4 = N3.frac (544349023840646368476519418028876547808708728386321710666533116766928294443054842575041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c21ac96a55df9230
  have hBridge2 : q11EdgeS005G012082P01AtanP3 = N3.frac (112695892245045362568406734946821598247866581607492753006896964881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_245a74ebef908b72
  have hBridge3 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge10 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112695892245045362568406734946821598247866581607492753006896964881 : Int) * (4830247252109390813361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (544349023840646368476519418028876547808708728386321710666533116766928294443054842575041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P01AtanP3 * (q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (544349023840646368476519418028876547808708728386321710666533116766928294443054842575041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (544349023840646368476519418028876547808708728386321710666533116766928294443054842575041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (544349023840646368476519418028876547808708728386321710666533116766928294443054842575041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P01AtanP3 * (q11EdgeS005G012082P01AtanDown ^ 2)) = q11EdgeS005G012082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01AtanDown ^ 2) 3 q11EdgeS005G012082P01AtanP3 q11EdgeS005G012082P01AtanP4 q11EdgeS005G012082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d4f3b1899e9d4b42 : q11EdgeS005G012082P01AtanP5 = N3.frac (2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanP5_exact : (q11EdgeS005G012082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G012082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G012082P01AtanP5 = N3.frac (2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4f3b1899e9d4b42
  have hBridge2 : q11EdgeS005G012082P01AtanP4 = N3.frac (544349023840646368476519418028876547808708728386321710666533116766928294443054842575041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c21ac96a55df9230
  have hBridge3 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge10 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (544349023840646368476519418028876547808708728386321710666533116766928294443054842575041 : Int) * (4830247252109390813361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P01AtanP4 * (q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P01AtanP4 * (q11EdgeS005G012082P01AtanDown ^ 2)) = q11EdgeS005G012082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01AtanDown ^ 2) 4 q11EdgeS005G012082P01AtanP4 q11EdgeS005G012082P01AtanP5 q11EdgeS005G012082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3d8c21a4a8f2ed64 : q11EdgeS005G012082P01AtanP6 = N3.frac (12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanP6_exact : (q11EdgeS005G012082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G012082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G012082P01AtanP6 = N3.frac (12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3d8c21a4a8f2ed64
  have hBridge2 : q11EdgeS005G012082P01AtanP5 = N3.frac (2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4f3b1899e9d4b42
  have hBridge3 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-69499980231 : Int) * (-69499980231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4830247252109390813361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G012082P01AtanDown ^ 2) = (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanDown) := pow_two q11EdgeS005G012082P01AtanDown
  have hBridge10 : (q11EdgeS005G012082P01AtanDown ^ 2) = N3.frac (4830247252109390813361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2629340376594711389707682031758237571268751129906297287372280436587275485799789196628074659764145546667922801 : Int) * (4830247252109390813361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G012082P01AtanP5 * (q11EdgeS005G012082P01AtanDown ^ 2)) = N3.frac (12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G012082P01AtanP5 * (q11EdgeS005G012082P01AtanDown ^ 2)) = q11EdgeS005G012082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G012082P01AtanDown ^ 2) 5 q11EdgeS005G012082P01AtanP5 q11EdgeS005G012082P01AtanP6 q11EdgeS005G012082P01AtanP5_exact hBridge19
def q11EdgeS005G012082P01AtanSeries : QI := ⟨((-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221 : Rat) / (455 * 2 ^ 520)), ((-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS005G012082P01AtanShifted : QI := ⟨((59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Rat) / (43392181396484375 * 2 ^ 520)), ((11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS005G012082P01AtanPositive : QI := ⟨((59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Rat) / (43392181396484375 * 2 ^ 520)), ((11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS005G012082P01AtanValue : QI := ⟨((440378297875 : Rat) / 1099511627776), ((440378297877 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6fb3c6cc224603db : q11EdgeS005G012082P01AtanSeries.lo = N3.frac (-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fafcac47c95a5d8 : q11EdgeS005G012082P01AtanSeries.hi = N3.frac (-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanSeries_exact : atser q11EdgeS005G012082P01AtanRatio = q11EdgeS005G012082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G012082P01AtanRatio q11EdgeS005G012082P01AtanDown q11EdgeS005G012082P01AtanUp q11EdgeS005G012082P01AtanH0 q11EdgeS005G012082P01AtanP6 q11EdgeS005G012082P01AtanSeries
    q11EdgeS005G012082P01AtanDown_exact q11EdgeS005G012082P01AtanUp_exact q11EdgeS005G012082P01AtanH0_exact q11EdgeS005G012082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P01AtanDown = N3.frac (-69499980231) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G012082P01AtanUp = N3.frac (-34749990115) (549755813888) := by simp only [q11EdgeS005G012082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G012082P01AtanH0 = N3.frac (90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a980b2f891bd0be1
  have hBridge7 : q11EdgeS005G012082P01AtanP6 = N3.frac (12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3d8c21a4a8f2ed64
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-69499980231 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G012082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-69499980231 : Int) * (90258664440837587239448543758240264030911613336676817644795180296743551259950687893373652072068848119332752345820467641287 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (-6272975394314674982223411654539436793496577499807354773549257010667757526243307950624319854905057131564567816945341376544621699397297 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanH0) = N3.frac (-6272975394314674982223411654539436793496577499807354773549257010667757526243307950624319854905057131564567816945341376544621699397297) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G012082P01AtanDown) = N3.frac (69499980231) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-69499980231) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (69499980231 : Int) * (12700364128906875490267245743561177738468037939534745380648149511780569384815067037646660637198084840559805087853582910569747344161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (882675055885529382213552012084320748362605925023022777292664961035481873854570990707382647048432759649967240579037230507116881365854253281191 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G012082P01AtanDown) * q11EdgeS005G012082P01AtanP6) = N3.frac (882675055885529382213552012084320748362605925023022777292664961035481873854570990707382647048432759649967240579037230507116881365854253281191) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (882675055885529382213552012084320748362605925023022777292664961035481873854570990707382647048432759649967240579037230507116881365854253281191 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (882675055885529382213552012084320748362605925023022777292664961035481873854570990707382647048432759649967240579037230507116881365854253281191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G012082P01AtanDown) * q11EdgeS005G012082P01AtanP6) / (13 : Rat)) = N3.frac (882675055885529382213552012084320748362605925023022777292664961035481873854570990707382647048432759649967240579037230507116881365854253281191) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-6272975394314674982223411654539436793496577499807354773549257010667757526243307950624319854905057131564567816945341376544621699397297 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (882675055885529382213552012084320748362605925023022777292664961035481873854570990707382647048432759649967240579037230507116881365854253281191 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanH0) - (((-q11EdgeS005G012082P01AtanDown) * q11EdgeS005G012082P01AtanP6) / (13 : Rat))) = N3.frac (-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-6272975394314674982223411654539436793496577499807354773549257010667757526243307950624319854905057131564567816945341376544621699397297 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (882675055885529382213552012084320748362605925023022777292664961035481873854570990707382647048432759649967240579037230507116881365854253281191 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-98586304959925480226492382369122661955771082168028997691700003653463372154221320007527528193272356438785942541814420484671806057021453933510863634872562039851 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanH0) + (((-q11EdgeS005G012082P01AtanDown) * q11EdgeS005G012082P01AtanP6) / (13 : Rat))) = N3.frac (-98586304959925480226492382369122661955771082168028997691700003653463372154221320007527528193272356438785942541814420484671806057021453933510863634872562039851) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-34749990115 : Int) * 1099511627776 - (-69499980231 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G012082P01AtanUp - q11EdgeS005G012082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-98586304959925480226492382369122661955771082168028997691700003653463372154221320007527528193272356438785942541814420484671806057021453933510863634872562039851 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanH0) + (((-q11EdgeS005G012082P01AtanDown) * q11EdgeS005G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P01AtanUp - q11EdgeS005G012082P01AtanDown)) = N3.frac (-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G012082P01AtanSeries.lo = N3.frac (-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fb3c6cc224603db
  have hBridge53 : q11EdgeS005G012082P01AtanSeries.hi = N3.frac (-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fafcac47c95a5d8
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanH0) - (((-q11EdgeS005G012082P01AtanDown) * q11EdgeS005G012082P01AtanP6) / (13 : Rat))) = q11EdgeS005G012082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G012082P01AtanDown * q11EdgeS005G012082P01AtanH0) + (((-q11EdgeS005G012082P01AtanDown) * q11EdgeS005G012082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G012082P01AtanUp - q11EdgeS005G012082P01AtanDown)) = q11EdgeS005G012082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0d95fdc8a3ed878a : q11EdgeS005G012082P01AtanShifted.lo = N3.frac (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35ec2464d95c7c34 : q11EdgeS005G012082P01AtanShifted.hi = N3.frac (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanShifted_exact : atanS q11EdgeS005G012082P01AtanReduced = q11EdgeS005G012082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G012082P01AtanReduced q11EdgeS005G012082P01AtanRatio q11EdgeS005G012082P01AtanIndex q11EdgeS005G012082P01AtanSeries q11EdgeS005G012082P01AtanShifted
    q11EdgeS005G012082P01AtanIndex_exact q11EdgeS005G012082P01AtanRatio_exact q11EdgeS005G012082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G012082P01AtanSeries.lo = N3.frac (-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fb3c6cc224603db
  have hBridge9 : q11EdgeS005G012082P01AtanSeries.hi = N3.frac (-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fafcac47c95a5d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((463647609000806116214 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-98586304959925542013746294356179416904411928070481383074114755265057782640768592491258698013241705955571235932107595982378646589627589431692559244670291723221 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G012082P01AtanSeries.lo) = N3.frac (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((463647609000806116215 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (-98586304958505084636098605903844035216215191498913385536787441779822455737591775866364534836117617161892053694936699231011566043604025104576787465058200009771 : Int) * 1000000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G012082P01AtanSeries.hi) = N3.frac (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G012082P01AtanShifted.lo = N3.frac (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d95fdc8a3ed878a
  have hBridge21 : q11EdgeS005G012082P01AtanShifted.hi = N3.frac (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35ec2464d95c7c34
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G012082P01AtanSeries.lo) = q11EdgeS005G012082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt27 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt28 : (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G012082P01AtanSeries.hi) = q11EdgeS005G012082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G012082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dc8337b968ca8bdd : q11EdgeS005G012082P01AtanPositive.lo = N3.frac (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7185bf81aeda2ef9 : q11EdgeS005G012082P01AtanPositive.hi = N3.frac (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G012082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G012082P01AtanPositive_exact : atanP q11EdgeS005G012082P01AtanMagnitude = q11EdgeS005G012082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G012082P01AtanMagnitude q11EdgeS005G012082P01AtanReduced q11EdgeS005G012082P01AtanShifted q11EdgeS005G012082P01AtanPositive
    q11EdgeS005G012082P01AtanReduced_exact q11EdgeS005G012082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P01AtanMagnitude = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (189294258223909696343 : Int) * 1 ≤ (1 : Int) * 447072573706250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G012082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P01AtanShifted.lo = N3.frac (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d95fdc8a3ed878a
  have hBridge10 : q11EdgeS005G012082P01AtanShifted.hi = N3.frac (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35ec2464d95c7c34
  have hBridge11 : q11EdgeS005G012082P01AtanPositive.lo = N3.frac (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc8337b968ca8bdd
  have hBridge12 : q11EdgeS005G012082P01AtanPositive.hi = N3.frac (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7185bf81aeda2ef9
  have hInt13 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt15 : (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G012082P01AtanShifted.lo = q11EdgeS005G012082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt19 : (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G012082P01AtanShifted.hi = q11EdgeS005G012082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G012082P01AtanValue_exact : atanI q11EdgeS005G012082P01AtanArgument = q11EdgeS005G012082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G012082P01AtanArgument q11EdgeS005G012082P01AtanMagnitude q11EdgeS005G012082P01AtanPositive q11EdgeS005G012082P01AtanValue
    q11EdgeS005G012082P01AtanMagnitude_exact q11EdgeS005G012082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P01AtanArgument = N3.frac (189294258223909696343) (447072573706250000000) := by simp only [q11EdgeS005G012082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (447072573706250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 447072573706250000000 ≤ (189294258223909696343 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G012082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G012082P01AtanPositive.lo = N3.frac (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc8337b968ca8bdd
  have hBridge10 : q11EdgeS005G012082P01AtanPositive.hi = N3.frac (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7185bf81aeda2ef9
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (440378297875 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43669190317842046531286875046615935493482658332071663709236708711851451814007469389884721150978269859301470191534323436869012275791954767688470374293439413377698756047142912 rfl
  have hInt13 : (59653414955824226629722548068234248298679357004441849381826102758164016520212666839304088363344801445911302563445357070185178815511504238323936544060147982129730225472828987 : Int) * 1099511627776 < ((440378297875 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105270082341432408554313256159039825932374554762887784212253048536522635922405222857304068049850369291063873936269659794050372897045830616237977631023168586622301243952857087 rfl
  have hBridge14 : (rdn q11EdgeS005G012082P01AtanPositive.lo) = N3.frac (440378297875) 1099511627776 := root129_rdn_cert (440378297875 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((440378297877 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8735133868951662045332322216704380094848728694004339480669706238179646769433573968148988704371386207097755292027249283146057294482740245206976585982292273192238144074809343 rfl
  have hInt17 : (11930682991191938400346544943847332894110015363812545415272388177365567145362839326834871518100231947994536676847346592233454820125637758338295324099086085415153514871410369 : Int) * 1099511627776 ≤ (440378297877 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21052720662903228971787704024426772190322713924987550103628245211495170777848964481288769135794341622975313533533547363037819740084816831578313015081029326807761855925190656 rfl
  have hBridge18 : (rup q11EdgeS005G012082P01AtanPositive.hi) = N3.frac (440378297877) 1099511627776 := root129_rup_cert (440378297877 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G012082P01AtanValue.lo = N3.frac (440378297875) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G012082P01AtanValue.hi = N3.frac (440378297877) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (440378297875 : Int) * 1099511627776 = (440378297875 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G012082P01AtanPositive.lo) = q11EdgeS005G012082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (440378297877 : Int) * 1099511627776 = (440378297877 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G012082P01AtanPositive.hi) = q11EdgeS005G012082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G012082P01 : EV := ⟨⟨((36199378633 : Rat) / 549755813888), ((72398757295 : Rat) / 1099511627776)⟩, ⟨((424975463251 : Rat) / 2199023255552), ((212487731679 : Rat) / 1099511627776)⟩, ⟨((440378297875 : Rat) / 1099511627776), ((440378297877 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G012082P01AtU_exact : edge q11EdgeS005G012082P01U q11EdgeS005G012082Y = q11EdgeS005G012082P01 := by
  refine q11Edge082_exact q11EdgeS005G012082P01U q11EdgeS005G012082Y q11EdgeS005G012082P01LogArgument q11EdgeS005G012082P01AtanArgument q11EdgeS005G012082P01LogValue q11EdgeS005G012082P01AtanValue q11EdgeS005G012082P01
    q11EdgeS005G012082P01LogArgument_exact q11EdgeS005G012082P01AtanArgument_exact q11EdgeS005G012082P01LogValue_exact q11EdgeS005G012082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G012082P01U = N3.frac (189294258223909696343) (400179915796059222500) := by simp only [q11EdgeS005G012082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (400179915796059222500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 400179915796059222500 ≤ (189294258223909696343 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G012082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (160071966318423689 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 160071966318423689 ≤ (178829029482500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G012082P01LogValue.lo = N3.frac (424975463251) (1099511627776) := by simp only [q11EdgeS005G012082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G012082P01LogValue.hi = N3.frac (212487731679) (549755813888) := by simp only [q11EdgeS005G012082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (424975463251 : Int) * (2199023255552 : Int) = (424975463251 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.lo) = N3.frac (424975463251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (212487731679 : Int) * (1099511627776 : Int) = (212487731679 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.hi) = N3.frac (212487731679) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G012082P01AtanValue.lo = N3.frac (440378297875) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G012082P01AtanValue.hi = N3.frac (440378297877) (1099511627776) := by simp only [q11EdgeS005G012082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((424975463251 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1774047792301 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1774047792301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (189294258223909696343 : Int) * (-1774047792301 : Int) * (880004941240375381154143928320000 : Int) = (-335817060897382410130086443255243 : Int) * 400179915796059222500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.lo) - (1 : Rat))) = N3.frac (-335817060897382410130086443255243) (880004941240375381154143928320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (178829029482500000 : Int) * (440378297875 : Int) * (5500030882752346132213399552 : Int) = (2461013237941923190615234375 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G012082Y * q11EdgeS005G012082P01AtanValue.lo) = N3.frac (2461013237941923190615234375) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (880004941240375381154143928320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-335817060897382410130086443255243 : Int) * 5500030882752346132213399552 + (2461013237941923190615234375 : Int) * 880004941240375381154143928320000) * (880004941240375381154143928320000 : Int) = (57945057173325300368351056744757 : Int) * 880004941240375381154143928320000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P01AtanValue.lo)) = N3.frac (57945057173325300368351056744757) (880004941240375381154143928320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((212487731679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-887023896097 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.hi) - (1 : Rat)) = N3.frac (-887023896097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (400179915796059222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (189294258223909696343 : Int) * (-887023896097 : Int) * (440002470620187690577071964160000 : Int) = (-167908530438563962250064052873271 : Int) * 400179915796059222500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.hi) - (1 : Rat))) = N3.frac (-167908530438563962250064052873271) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (160071966318423689 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (178829029482500000 : Int) * (440378297877 : Int) * (5500030882752346132213399552 : Int) = (2461013237953100004957890625 : Int) * 160071966318423689 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G012082Y * q11EdgeS005G012082P01AtanValue.hi) = N3.frac (2461013237953100004957890625) (5500030882752346132213399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5500030882752346132213399552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (440002470620187690577071964160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-167908530438563962250064052873271 : Int) * 5500030882752346132213399552 + (2461013237953100004957890625 : Int) * 440002470620187690577071964160000) * (440002470620187690577071964160000 : Int) = (28972528597684038146567197126729 : Int) * 440002470620187690577071964160000 * 5500030882752346132213399552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P01AtanValue.hi)) = N3.frac (28972528597684038146567197126729) (440002470620187690577071964160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (880004941240375381154143928320000 : Nat) := by decide +kernel
  have hInt79 : (72398757266 : Int) * 880004941240375381154143928320000 ≤ (57945057173325300368351056744757 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (57945057173325300368351056744757 : Int) * 1099511627776 < ((72398757266 : Int)+1) * 880004941240375381154143928320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P01AtanValue.lo))) = N3.frac (72398757266) 1099511627776 := root129_rdn_cert (72398757266 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440002470620187690577071964160000 : Nat) := by decide +kernel
  have hInt83 : ((72398757295 : Int)-1) * 440002470620187690577071964160000 < (28972528597684038146567197126729 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (28972528597684038146567197126729 : Int) * 1099511627776 ≤ (72398757295 : Int) * 440002470620187690577071964160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P01AtanValue.hi))) = N3.frac (72398757295) 1099511627776 := root129_rup_cert (72398757295 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G012082P01.g.lo = N3.frac (36199378633) (549755813888) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (72398757266 : Int) * 549755813888 = (36199378633 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P01AtanValue.lo))) = q11EdgeS005G012082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G012082P01.g.hi = N3.frac (72398757295) (1099511627776) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (72398757295 : Int) * 1099511627776 = (72398757295 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G012082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G012082Y * q11EdgeS005G012082P01AtanValue.hi))) = q11EdgeS005G012082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G012082P01.l.lo = N3.frac (424975463251) (2199023255552) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (424975463251 : Int) * 2199023255552 = (424975463251 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.lo) = q11EdgeS005G012082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G012082P01.l.hi = N3.frac (212487731679) (1099511627776) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (212487731679 : Int) * 1099511627776 = (212487731679 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G012082P01LogValue.hi) = q11EdgeS005G012082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G012082P01.a.lo = N3.frac (440378297875) (1099511627776) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (440378297875 : Int) * 1099511627776 = (440378297875 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G012082P01AtanValue.lo = q11EdgeS005G012082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G012082P01.a.hi = N3.frac (440378297877) (1099511627776) := by simp only [q11EdgeS005G012082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (440378297877 : Int) * 1099511627776 = (440378297877 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G012082P01AtanValue.hi = q11EdgeS005G012082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G012082P01_exact : edge (q11EdgeS005G012082X - pinnedEdge 1) q11EdgeS005G012082Y = q11EdgeS005G012082P01 := by
  rw [q11EdgeS005G012082P01U_exact]
  exact q11EdgeS005G012082P01AtU_exact

end Li2Lean.P0.Q11Data
end
