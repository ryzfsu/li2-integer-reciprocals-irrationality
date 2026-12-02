/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G000.Coordinates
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

def q11EdgeS005G000082P03U : Rat := ((110665000675301446959 : Rat) / 114898573690271611250)
def q11EdgeS005G000082P03LogArgument : Rat := ((27312703139242075692414779889919090347681 : Rat) / 13201682236058775706546389797671126562500)
def q11EdgeS005G000082P03AtanArgument : Rat := ((36888333558433815653 : Rat) / 40914491815625000000)
theorem q11EdgeS005G000082P03U_exact : q11EdgeS005G000082X - pinnedEdge 3 = q11EdgeS005G000082P03U := by
  have hBridge1 : q11EdgeS005G000082X = N3.frac (729906436926884815961) (459594294761086445000) := by simp only [q11EdgeS005G000082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (114898573690271611250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((729906436926884815961 : Int) * 32 - (20 : Int) * 459594294761086445000) * (114898573690271611250 : Int) = (110665000675301446959 : Int) * 459594294761086445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082X - pinnedEdge 3) = N3.frac (110665000675301446959) (114898573690271611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G000082P03U = N3.frac (110665000675301446959) (114898573690271611250) := by simp only [q11EdgeS005G000082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (114898573690271611250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (114898573690271611250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (110665000675301446959 : Int) * 114898573690271611250 = (110665000675301446959 : Int) * 114898573690271611250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G000082X - pinnedEdge 3) = q11EdgeS005G000082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G000082P03LogArgument_exact : q11EdgeS005G000082P03U ^ 2 + q11EdgeS005G000082Y ^ 2 = q11EdgeS005G000082P03LogArgument := by
  have hBridge1 : q11EdgeS005G000082P03U = N3.frac (110665000675301446959) (114898573690271611250) := by simp only [q11EdgeS005G000082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (114898573690271611250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (114898573690271611250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (13201682236058775706546389797671126562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (110665000675301446959 : Int) * (110665000675301446959 : Int) * (13201682236058775706546389797671126562500 : Int) = (12246742374464469711467514264919090347681 : Int) * 114898573690271611250 * 114898573690271611250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P03U * q11EdgeS005G000082P03U) = N3.frac (12246742374464469711467514264919090347681) (13201682236058775706546389797671126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03U ^ 2) = (q11EdgeS005G000082P03U * q11EdgeS005G000082P03U) := pow_two q11EdgeS005G000082P03U
  have hBridge8 : (q11EdgeS005G000082P03U ^ 2) = N3.frac (12246742374464469711467514264919090347681) (13201682236058775706546389797671126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (98194780357500000 : Int) * (98194780357500000 : Int) * (8449076631077616452189689470509521 : Int) = (9642214889457667827806250000000000 : Int) * 91918858952217289 * 91918858952217289 := by decide +kernel
  have hBridge14 : (q11EdgeS005G000082Y * q11EdgeS005G000082Y) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G000082Y ^ 2) = (q11EdgeS005G000082Y * q11EdgeS005G000082Y) := pow_two q11EdgeS005G000082Y
  have hBridge16 : (q11EdgeS005G000082Y ^ 2) = N3.frac (9642214889457667827806250000000000) (8449076631077616452189689470509521) := hBridge15.trans hBridge14
  have hInt17 : (13201682236058775706546389797671126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8449076631077616452189689470509521 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (13201682236058775706546389797671126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((12246742374464469711467514264919090347681 : Int) * 8449076631077616452189689470509521 + (9642214889457667827806250000000000 : Int) * 13201682236058775706546389797671126562500) * (13201682236058775706546389797671126562500 : Int) = (27312703139242075692414779889919090347681 : Int) * 13201682236058775706546389797671126562500 * 8449076631077616452189689470509521 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G000082P03U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = N3.frac (27312703139242075692414779889919090347681) (13201682236058775706546389797671126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082P03LogArgument = N3.frac (27312703139242075692414779889919090347681) (13201682236058775706546389797671126562500) := by simp only [q11EdgeS005G000082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (13201682236058775706546389797671126562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13201682236058775706546389797671126562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27312703139242075692414779889919090347681 : Int) * 13201682236058775706546389797671126562500 = (27312703139242075692414779889919090347681 : Int) * 13201682236058775706546389797671126562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G000082P03U ^ 2) + (q11EdgeS005G000082Y ^ 2)) = q11EdgeS005G000082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G000082P03AtanArgument_exact : q11EdgeS005G000082P03U / q11EdgeS005G000082Y = q11EdgeS005G000082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G000082P03U = N3.frac (110665000675301446959) (114898573690271611250) := by simp only [q11EdgeS005G000082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (114898573690271611250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (98194780357500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (110665000675301446959 : Int) * 91918858952217289 * (40914491815625000000 : Int) = (36888333558433815653 : Int) * 114898573690271611250 * (98194780357500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P03U / q11EdgeS005G000082Y) = N3.frac (36888333558433815653) (40914491815625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G000082P03AtanArgument = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (36888333558433815653 : Int) * 40914491815625000000 = (36888333558433815653 : Int) * 40914491815625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P03U / q11EdgeS005G000082Y) = q11EdgeS005G000082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G000082P03LogK : Int := 1
def q11EdgeS005G000082P03LogDown : Rat := ((1137379091187 : Rat) / 1099511627776)
def q11EdgeS005G000082P03LogUp : Rat := ((284344772797 : Rat) / 274877906944)
def q11EdgeS005G000082P03LogY : Rat := ((37867463411 : Rat) / 2236890718963)
theorem q11EdgeS005G000082P03LogK_exact : logRed q11EdgeS005G000082P03LogArgument = q11EdgeS005G000082P03LogK := by
  have hBridge1 : q11EdgeS005G000082P03LogArgument = N3.frac (27312703139242075692414779889919090347681) (13201682236058775706546389797671126562500) := by simp only [q11EdgeS005G000082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13201682236058775706546389797671126562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-4099308812454112107288952420051638274779 : Int) * 27312703139242075692414779889919090347681 + (8480980125761880023053462738000377785119 : Int) * 13201682236058775706546389797671126562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G000082P03LogArgument.num = (27312703139242075692414779889919090347681 : Int) ∧ q11EdgeS005G000082P03LogArgument.den = (13201682236058775706546389797671126562500 : Nat) := N3.canonical hInt2 (-4099308812454112107288952420051638274779) (8480980125761880023053462738000377785119) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 27312703139242075692414779889919090347681 := by decide +kernel
  have hInt6 : (27312703139242075692414779889919090347681 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 27312703139242075692414779889919090347681 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 133 ≤ 13201682236058775706546389797671126562500 := by decide +kernel
  have hInt9 : (13201682236058775706546389797671126562500 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 13201682236058775706546389797671126562500 = 133 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (13201682236058775706546389797671126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (26403364472117551413092779595342253125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27312703139242075692414779889919090347681 : Int) * 1 * (26403364472117551413092779595342253125000 : Int) = (27312703139242075692414779889919090347681 : Int) * 13201682236058775706546389797671126562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P03LogArgument / pow2z (1 : Int)) = N3.frac (27312703139242075692414779889919090347681) (26403364472117551413092779595342253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26403364472117551413092779595342253125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (27312703139242075692414779889919090347681 : Int) * 3 ≤ (4 : Int) * 26403364472117551413092779595342253125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G000082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (26403364472117551413092779595342253125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 26403364472117551413092779595342253125000 ≤ (27312703139242075692414779889919090347681 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G000082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 133 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G000082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G000082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 27312703139242075692414779889919090347681 : Int) - (Nat.log2 13201682236058775706546389797671126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G000082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G000082P03LogDown_exact : rdn (q11EdgeS005G000082P03LogArgument / pow2z q11EdgeS005G000082P03LogK) = q11EdgeS005G000082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogArgument = N3.frac (27312703139242075692414779889919090347681) (13201682236058775706546389797671126562500) := by simp only [q11EdgeS005G000082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (13201682236058775706546389797671126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26403364472117551413092779595342253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27312703139242075692414779889919090347681 : Int) * 1 * (26403364472117551413092779595342253125000 : Int) = (27312703139242075692414779889919090347681 : Int) * 13201682236058775706546389797671126562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P03LogArgument / pow2z q11EdgeS005G000082P03LogK) = N3.frac (27312703139242075692414779889919090347681) (26403364472117551413092779595342253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26403364472117551413092779595342253125000 : Nat) := by decide +kernel
  have hInt17 : (1137379091187 : Int) * 26403364472117551413092779595342253125000 ≤ (27312703139242075692414779889919090347681 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (27312703139242075692414779889919090347681 : Int) * 1099511627776 < ((1137379091187 : Int)+1) * 26403364472117551413092779595342253125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G000082P03LogArgument / pow2z q11EdgeS005G000082P03LogK)) = N3.frac (1137379091187) 1099511627776 := root129_rdn_cert (1137379091187 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P03LogDown = N3.frac (1137379091187) (1099511627776) := by simp only [q11EdgeS005G000082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1137379091187 : Int) * 1099511627776 = (1137379091187 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G000082P03LogArgument / pow2z q11EdgeS005G000082P03LogK)) = q11EdgeS005G000082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P03LogUp_exact : rup (q11EdgeS005G000082P03LogArgument / pow2z q11EdgeS005G000082P03LogK) = q11EdgeS005G000082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G000082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G000082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogArgument = N3.frac (27312703139242075692414779889919090347681) (13201682236058775706546389797671126562500) := by simp only [q11EdgeS005G000082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (13201682236058775706546389797671126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (26403364472117551413092779595342253125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27312703139242075692414779889919090347681 : Int) * 1 * (26403364472117551413092779595342253125000 : Int) = (27312703139242075692414779889919090347681 : Int) * 13201682236058775706546389797671126562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P03LogArgument / pow2z q11EdgeS005G000082P03LogK) = N3.frac (27312703139242075692414779889919090347681) (26403364472117551413092779595342253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26403364472117551413092779595342253125000 : Nat) := by decide +kernel
  have hInt17 : ((1137379091188 : Int)-1) * 26403364472117551413092779595342253125000 < (27312703139242075692414779889919090347681 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (27312703139242075692414779889919090347681 : Int) * 1099511627776 ≤ (1137379091188 : Int) * 26403364472117551413092779595342253125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G000082P03LogArgument / pow2z q11EdgeS005G000082P03LogK)) = N3.frac (1137379091188) 1099511627776 := root129_rup_cert (1137379091188 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G000082P03LogUp = N3.frac (284344772797) (274877906944) := by simp only [q11EdgeS005G000082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1137379091188 : Int) * 274877906944 = (284344772797 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G000082P03LogArgument / pow2z q11EdgeS005G000082P03LogK)) = q11EdgeS005G000082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G000082P03LogY_exact : logCoordinate q11EdgeS005G000082P03LogDown = q11EdgeS005G000082P03LogY := by
  have hBridge1 : q11EdgeS005G000082P03LogDown = N3.frac (1137379091187) (1099511627776) := by simp only [q11EdgeS005G000082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137379091187 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (37867463411 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G000082P03LogDown - (1 : Rat)) = N3.frac (37867463411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1137379091187 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2236890718963 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G000082P03LogDown + (1 : Rat)) = N3.frac (2236890718963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (37867463411 : Int) * 1099511627776 * (2236890718963 : Int) = (37867463411 : Int) * 1099511627776 * (2236890718963 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G000082P03LogDown - (1 : Rat)) / (q11EdgeS005G000082P03LogDown + (1 : Rat))) = N3.frac (37867463411) (2236890718963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G000082P03LogDown = ((q11EdgeS005G000082P03LogDown - (1 : Rat)) / (q11EdgeS005G000082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G000082P03LogDown = N3.frac (37867463411) (2236890718963) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37867463411 : Int) * 2236890718963 = (37867463411 : Int) * 2236890718963 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G000082P03LogDown = q11EdgeS005G000082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G000082P03LogH0 : Rat := ((10869070519018091125164024256267086433858535178195748605841345650551880161291701411886222751273999452477929118520769301478377932 : Rat) / 10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785)
def q11EdgeS005G000082P03LogH1 : Rat := ((724127114073721051381008989441171840052400527209105102256127505812440749818994219803361068128505712707 : Rat) / 2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265)
def q11EdgeS005G000082P03LogH2 : Rat := ((86834188578374604616880704022972206289857608886677494019442396960771327906912 : Rat) / 434082067093277823335636939877966881871500350459268077442823646371154841437185)
def q11EdgeS005G000082P03LogH3 : Rat := ((2479197233074247196333279626683238196948322741478495 : Rat) / 17350512399213873114824243689269933985492565407389573)
def q11EdgeS005G000082P03LogH4 : Rat := ((55053386477477528339543348 : Rat) / 495364328769697897731741531)
def q11EdgeS005G000082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P03LogP1 : Rat := ((1433944785183423754921 : Rat) / 5003680088582807047795369)
def q11EdgeS005G000082P03LogP2 : Rat := ((2056197646954735298661816347839319071716241 : Rat) / 25036814428880047784739168382784897525963297846161)
def q11EdgeS005G000082P03LogP3 : Rat := ((2948473893157169305835691280014110341885335331051186012039371961 : Rat) / 125276209839329819144483965332746574854689855832400599550598454941170228409)
def q11EdgeS005G000082P03LogP4 : Rat := ((4227948763342190264234586939533917783600968626708924018875439782529866502977223170081 : Rat) / 626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921)
def q11EdgeS005G000082P03LogP5 : Rat := ((6062645081217239137662780894460088842862104264724060892071346054782055223387227909323759477179060043718601 : Rat) / 3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849)
def q11EdgeS005G000082P03LogP6 : Rat := ((8693498298629394639099638764155587090387567387056351673059249573944227609957049433544524578416612130076602913337969215312985521 : Rat) / 15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281)
theorem q11EdgeS005G000082P03LogH6_exact : hsum (q11EdgeS005G000082P03LogY ^ 2) 6 0 = q11EdgeS005G000082P03LogH6 := by
  have hBridge1 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge8 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G000082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G000082P03LogH5_exact : hsum (q11EdgeS005G000082P03LogY ^ 2) 5 1 = q11EdgeS005G000082P03LogH5 := by
  have hBridge1 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge8 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1433944785183423754921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5003680088582807047795369 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH6)) = q11EdgeS005G000082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 5 0 q11EdgeS005G000082P03LogH6 q11EdgeS005G000082P03LogH5 q11EdgeS005G000082P03LogH6_exact hBridge32
theorem q11EdgeS005G000082P03LogH4_exact : hsum (q11EdgeS005G000082P03LogY ^ 2) 4 2 = q11EdgeS005G000082P03LogH4 := by
  have hBridge1 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge8 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogH4 = N3.frac (55053386477477528339543348) (495364328769697897731741531) := by simp only [q11EdgeS005G000082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55040480974410877525749059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1433944785183423754921 : Int) * (1 : Int) * (55040480974410877525749059 : Int) = (1433944785183423754921 : Int) * 5003680088582807047795369 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH5) = N3.frac (1433944785183423754921) (55040480974410877525749059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55040480974410877525749059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (495364328769697897731741531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55040480974410877525749059 + (1433944785183423754921 : Int) * 9) * (495364328769697897731741531 : Int) = (55053386477477528339543348 : Int) * 9 * 55040480974410877525749059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH5)) = N3.frac (55053386477477528339543348) (495364328769697897731741531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (495364328769697897731741531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (495364328769697897731741531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55053386477477528339543348 : Int) * 495364328769697897731741531 = (55053386477477528339543348 : Int) * 495364328769697897731741531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH5)) = q11EdgeS005G000082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 4 1 q11EdgeS005G000082P03LogH5 q11EdgeS005G000082P03LogH4 q11EdgeS005G000082P03LogH5_exact hBridge32
theorem q11EdgeS005G000082P03LogH3_exact : hsum (q11EdgeS005G000082P03LogY ^ 2) 3 3 = q11EdgeS005G000082P03LogH3 := by
  have hBridge1 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge8 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogH3 = N3.frac (2479197233074247196333279626683238196948322741478495) (17350512399213873114824243689269933985492565407389573) := by simp only [q11EdgeS005G000082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P03LogH4 = N3.frac (55053386477477528339543348) (495364328769697897731741531) := by simp only [q11EdgeS005G000082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (495364328769697897731741531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2478644628459124730689177669895704855070366486769939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1433944785183423754921 : Int) * (55053386477477528339543348 : Int) * (2478644628459124730689177669895704855070366486769939 : Int) = (78943516446066520585993826790477411136607815508 : Int) * 5003680088582807047795369 * 495364328769697897731741531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH4) = N3.frac (78943516446066520585993826790477411136607815508) (2478644628459124730689177669895704855070366486769939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2478644628459124730689177669895704855070366486769939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17350512399213873114824243689269933985492565407389573 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2478644628459124730689177669895704855070366486769939 + (78943516446066520585993826790477411136607815508 : Int) * 7) * (17350512399213873114824243689269933985492565407389573 : Int) = (2479197233074247196333279626683238196948322741478495 : Int) * 7 * 2478644628459124730689177669895704855070366486769939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH4)) = N3.frac (2479197233074247196333279626683238196948322741478495) (17350512399213873114824243689269933985492565407389573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17350512399213873114824243689269933985492565407389573 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17350512399213873114824243689269933985492565407389573 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2479197233074247196333279626683238196948322741478495 : Int) * 17350512399213873114824243689269933985492565407389573 = (2479197233074247196333279626683238196948322741478495 : Int) * 17350512399213873114824243689269933985492565407389573 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH4)) = q11EdgeS005G000082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 3 2 q11EdgeS005G000082P03LogH4 q11EdgeS005G000082P03LogH3 q11EdgeS005G000082P03LogH4_exact hBridge32
theorem q11EdgeS005G000082P03LogH2_exact : hsum (q11EdgeS005G000082P03LogY ^ 2) 2 4 = q11EdgeS005G000082P03LogH2 := by
  have hBridge1 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge8 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogH2 = N3.frac (86834188578374604616880704022972206289857608886677494019442396960771327906912) (434082067093277823335636939877966881871500350459268077442823646371154841437185) := by simp only [q11EdgeS005G000082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P03LogH3 = N3.frac (2479197233074247196333279626683238196948322741478495) (17350512399213873114824243689269933985492565407389573) := by simp only [q11EdgeS005G000082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17350512399213873114824243689269933985492565407389573 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (86816413418655564667127387975593376374300070091853615488564729274230968287437 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1433944785183423754921 : Int) * (2479197233074247196333279626683238196948322741478495 : Int) * (86816413418655564667127387975593376374300070091853615488564729274230968287437 : Int) = (3555031943807989950663209475765983111507758964775706175533537308071923895 : Int) * 5003680088582807047795369 * 17350512399213873114824243689269933985492565407389573 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH3) = N3.frac (3555031943807989950663209475765983111507758964775706175533537308071923895) (86816413418655564667127387975593376374300070091853615488564729274230968287437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (86816413418655564667127387975593376374300070091853615488564729274230968287437 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (434082067093277823335636939877966881871500350459268077442823646371154841437185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 86816413418655564667127387975593376374300070091853615488564729274230968287437 + (3555031943807989950663209475765983111507758964775706175533537308071923895 : Int) * 5) * (434082067093277823335636939877966881871500350459268077442823646371154841437185 : Int) = (86834188578374604616880704022972206289857608886677494019442396960771327906912 : Int) * 5 * 86816413418655564667127387975593376374300070091853615488564729274230968287437 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH3)) = N3.frac (86834188578374604616880704022972206289857608886677494019442396960771327906912) (434082067093277823335636939877966881871500350459268077442823646371154841437185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (434082067093277823335636939877966881871500350459268077442823646371154841437185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (434082067093277823335636939877966881871500350459268077442823646371154841437185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (86834188578374604616880704022972206289857608886677494019442396960771327906912 : Int) * 434082067093277823335636939877966881871500350459268077442823646371154841437185 = (86834188578374604616880704022972206289857608886677494019442396960771327906912 : Int) * 434082067093277823335636939877966881871500350459268077442823646371154841437185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH3)) = q11EdgeS005G000082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 2 3 q11EdgeS005G000082P03LogH3 q11EdgeS005G000082P03LogH2 q11EdgeS005G000082P03LogH3_exact hBridge32
theorem q11EdgeS005G000082P03LogH1_exact : hsum (q11EdgeS005G000082P03LogY ^ 2) 1 5 = q11EdgeS005G000082P03LogH1 := by
  have hBridge1 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge8 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogH1 = N3.frac (724127114073721051381008989441171840052400527209105102256127505812440749818994219803361068128505712707) (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265) := by simp only [q11EdgeS005G000082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P03LogH2 = N3.frac (86834188578374604616880704022972206289857608886677494019442396960771327906912) (434082067093277823335636939877966881871500350459268077442823646371154841437185) := by simp only [q11EdgeS005G000082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (434082067093277823335636939877966881871500350459268077442823646371154841437185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1433944785183423754921 : Int) * (86834188578374604616880704022972206289857608886677494019442396960771327906912 : Int) * (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 : Int) = (124515431887594280991376689378646516763489109376126345266465118054786540658850743155041154589913952 : Int) * 5003680088582807047795369 * 434082067093277823335636939877966881871500350459268077442823646371154841437185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH2) = N3.frac (124515431887594280991376689378646516763489109376126345266465118054786540658850743155041154589913952) (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 + (124515431887594280991376689378646516763489109376126345266465118054786540658850743155041154589913952 : Int) * 3) * (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 : Int) = (724127114073721051381008989441171840052400527209105102256127505812440749818994219803361068128505712707 : Int) * 3 * 2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH2)) = N3.frac (724127114073721051381008989441171840052400527209105102256127505812440749818994219803361068128505712707) (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (724127114073721051381008989441171840052400527209105102256127505812440749818994219803361068128505712707 : Int) * 2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 = (724127114073721051381008989441171840052400527209105102256127505812440749818994219803361068128505712707 : Int) * 2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH2)) = q11EdgeS005G000082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 1 4 q11EdgeS005G000082P03LogH2 q11EdgeS005G000082P03LogH1 q11EdgeS005G000082P03LogH2_exact hBridge32
theorem q11EdgeS005G000082P03LogH0_exact : hsum (q11EdgeS005G000082P03LogY ^ 2) 0 6 = q11EdgeS005G000082P03LogH0 := by
  have hBridge1 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge6 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge8 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G000082P03LogH0 = N3.frac (10869070519018091125164024256267086433858535178195748605841345650551880161291701411886222751273999452477929118520769301478377932) (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785) := by simp only [q11EdgeS005G000082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G000082P03LogH1 = N3.frac (724127114073721051381008989441171840052400527209105102256127505812440749818994219803361068128505712707) (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265) := by simp only [q11EdgeS005G000082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1433944785183423754921 : Int) * (724127114073721051381008989441171840052400527209105102256127505812440749818994219803361068128505712707 : Int) * (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 : Int) = (1038358299035934521476024108502317065804949243059564991997599857650765177121104590519805999998827781951386698976517203481147 : Int) * 5003680088582807047795369 * 2172007795925500371300052838255379580606911114299186927732583122083157889835006107180618080921747396265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH1) = N3.frac (1038358299035934521476024108502317065804949243059564991997599857650765177121104590519805999998827781951386698976517203481147) (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 + (1038358299035934521476024108502317065804949243059564991997599857650765177121104590519805999998827781951386698976517203481147 : Int) * 1) * (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 : Int) = (10869070519018091125164024256267086433858535178195748605841345650551880161291701411886222751273999452477929118520769301478377932 : Int) * 1 * 10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH1)) = N3.frac (10869070519018091125164024256267086433858535178195748605841345650551880161291701411886222751273999452477929118520769301478377932) (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10869070519018091125164024256267086433858535178195748605841345650551880161291701411886222751273999452477929118520769301478377932 : Int) * 10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 = (10869070519018091125164024256267086433858535178195748605841345650551880161291701411886222751273999452477929118520769301478377932 : Int) * 10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G000082P03LogY ^ 2) * q11EdgeS005G000082P03LogH1)) = q11EdgeS005G000082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 0 5 q11EdgeS005G000082P03LogH1 q11EdgeS005G000082P03LogH0 q11EdgeS005G000082P03LogH1_exact hBridge32
theorem q11EdgeS005G000082P03LogP0_exact : (q11EdgeS005G000082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P03LogP0 := by
  have hBridge1 : q11EdgeS005G000082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G000082P03LogP1_exact : (q11EdgeS005G000082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P03LogP1 := by
  have hBridge1 : q11EdgeS005G000082P03LogP1 = N3.frac (1433944785183423754921) (5003680088582807047795369) := by simp only [q11EdgeS005G000082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge10 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1433944785183423754921 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 1 * 5003680088582807047795369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P03LogP0 * (q11EdgeS005G000082P03LogY ^ 2)) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1433944785183423754921 : Int) * 5003680088582807047795369 = (1433944785183423754921 : Int) * 5003680088582807047795369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P03LogP0 * (q11EdgeS005G000082P03LogY ^ 2)) = q11EdgeS005G000082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 0 q11EdgeS005G000082P03LogP0 q11EdgeS005G000082P03LogP1 q11EdgeS005G000082P03LogP0_exact hBridge19
theorem q11EdgeS005G000082P03LogP2_exact : (q11EdgeS005G000082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P03LogP2 := by
  have hBridge1 : q11EdgeS005G000082P03LogP2 = N3.frac (2056197646954735298661816347839319071716241) (25036814428880047784739168382784897525963297846161) := by simp only [q11EdgeS005G000082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P03LogP1 = N3.frac (1433944785183423754921) (5003680088582807047795369) := by simp only [q11EdgeS005G000082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge10 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge9.trans hBridge8
  have hInt11 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25036814428880047784739168382784897525963297846161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1433944785183423754921 : Int) * (1433944785183423754921 : Int) * (25036814428880047784739168382784897525963297846161 : Int) = (2056197646954735298661816347839319071716241 : Int) * 5003680088582807047795369 * 5003680088582807047795369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P03LogP1 * (q11EdgeS005G000082P03LogY ^ 2)) = N3.frac (2056197646954735298661816347839319071716241) (25036814428880047784739168382784897525963297846161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25036814428880047784739168382784897525963297846161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25036814428880047784739168382784897525963297846161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2056197646954735298661816347839319071716241 : Int) * 25036814428880047784739168382784897525963297846161 = (2056197646954735298661816347839319071716241 : Int) * 25036814428880047784739168382784897525963297846161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P03LogP1 * (q11EdgeS005G000082P03LogY ^ 2)) = q11EdgeS005G000082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 1 q11EdgeS005G000082P03LogP1 q11EdgeS005G000082P03LogP2 q11EdgeS005G000082P03LogP1_exact hBridge19
theorem q11EdgeS005G000082P03LogP3_exact : (q11EdgeS005G000082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P03LogP3 := by
  have hBridge1 : q11EdgeS005G000082P03LogP3 = N3.frac (2948473893157169305835691280014110341885335331051186012039371961) (125276209839329819144483965332746574854689855832400599550598454941170228409) := by simp only [q11EdgeS005G000082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P03LogP2 = N3.frac (2056197646954735298661816347839319071716241) (25036814428880047784739168382784897525963297846161) := by simp only [q11EdgeS005G000082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge10 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge9.trans hBridge8
  have hInt11 : (25036814428880047784739168382784897525963297846161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (125276209839329819144483965332746574854689855832400599550598454941170228409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2056197646954735298661816347839319071716241 : Int) * (1433944785183423754921 : Int) * (125276209839329819144483965332746574854689855832400599550598454941170228409 : Int) = (2948473893157169305835691280014110341885335331051186012039371961 : Int) * 25036814428880047784739168382784897525963297846161 * 5003680088582807047795369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P03LogP2 * (q11EdgeS005G000082P03LogY ^ 2)) = N3.frac (2948473893157169305835691280014110341885335331051186012039371961) (125276209839329819144483965332746574854689855832400599550598454941170228409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125276209839329819144483965332746574854689855832400599550598454941170228409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (125276209839329819144483965332746574854689855832400599550598454941170228409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2948473893157169305835691280014110341885335331051186012039371961 : Int) * 125276209839329819144483965332746574854689855832400599550598454941170228409 = (2948473893157169305835691280014110341885335331051186012039371961 : Int) * 125276209839329819144483965332746574854689855832400599550598454941170228409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P03LogP2 * (q11EdgeS005G000082P03LogY ^ 2)) = q11EdgeS005G000082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 2 q11EdgeS005G000082P03LogP2 q11EdgeS005G000082P03LogP3 q11EdgeS005G000082P03LogP2_exact hBridge19
theorem q11EdgeS005G000082P03LogP4_exact : (q11EdgeS005G000082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P03LogP4 := by
  have hBridge1 : q11EdgeS005G000082P03LogP4 = N3.frac (4227948763342190264234586939533917783600968626708924018875439782529866502977223170081) (626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921) := by simp only [q11EdgeS005G000082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P03LogP3 = N3.frac (2948473893157169305835691280014110341885335331051186012039371961) (125276209839329819144483965332746574854689855832400599550598454941170228409) := by simp only [q11EdgeS005G000082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge10 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge9.trans hBridge8
  have hInt11 : (125276209839329819144483965332746574854689855832400599550598454941170228409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2948473893157169305835691280014110341885335331051186012039371961 : Int) * (1433944785183423754921 : Int) * (626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921 : Int) = (4227948763342190264234586939533917783600968626708924018875439782529866502977223170081 : Int) * 125276209839329819144483965332746574854689855832400599550598454941170228409 * 5003680088582807047795369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P03LogP3 * (q11EdgeS005G000082P03LogY ^ 2)) = N3.frac (4227948763342190264234586939533917783600968626708924018875439782529866502977223170081) (626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4227948763342190264234586939533917783600968626708924018875439782529866502977223170081 : Int) * 626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921 = (4227948763342190264234586939533917783600968626708924018875439782529866502977223170081 : Int) * 626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P03LogP3 * (q11EdgeS005G000082P03LogY ^ 2)) = q11EdgeS005G000082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 3 q11EdgeS005G000082P03LogP3 q11EdgeS005G000082P03LogP4 q11EdgeS005G000082P03LogP3_exact hBridge19
theorem q11EdgeS005G000082P03LogP5_exact : (q11EdgeS005G000082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P03LogP5 := by
  have hBridge1 : q11EdgeS005G000082P03LogP5 = N3.frac (6062645081217239137662780894460088842862104264724060892071346054782055223387227909323759477179060043718601) (3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849) := by simp only [q11EdgeS005G000082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P03LogP4 = N3.frac (4227948763342190264234586939533917783600968626708924018875439782529866502977223170081) (626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921) := by simp only [q11EdgeS005G000082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge10 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge9.trans hBridge8
  have hInt11 : (626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4227948763342190264234586939533917783600968626708924018875439782529866502977223170081 : Int) * (1433944785183423754921 : Int) * (3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849 : Int) = (6062645081217239137662780894460088842862104264724060892071346054782055223387227909323759477179060043718601 : Int) * 626842076746176153333348582469085016048170595757341104684728173761373128379511142043468421622437921 * 5003680088582807047795369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P03LogP4 * (q11EdgeS005G000082P03LogY ^ 2)) = N3.frac (6062645081217239137662780894460088842862104264724060892071346054782055223387227909323759477179060043718601) (3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6062645081217239137662780894460088842862104264724060892071346054782055223387227909323759477179060043718601 : Int) * 3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849 = (6062645081217239137662780894460088842862104264724060892071346054782055223387227909323759477179060043718601 : Int) * 3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P03LogP4 * (q11EdgeS005G000082P03LogY ^ 2)) = q11EdgeS005G000082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 4 q11EdgeS005G000082P03LogP4 q11EdgeS005G000082P03LogP5 q11EdgeS005G000082P03LogP4_exact hBridge19
theorem q11EdgeS005G000082P03LogP6_exact : (q11EdgeS005G000082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P03LogP6 := by
  have hBridge1 : q11EdgeS005G000082P03LogP6 = N3.frac (8693498298629394639099638764155587090387567387056351673059249573944227609957049433544524578416612130076602913337969215312985521) (15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281) := by simp only [q11EdgeS005G000082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082P03LogP5 = N3.frac (6062645081217239137662780894460088842862104264724060892071346054782055223387227909323759477179060043718601) (3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849) := by simp only [q11EdgeS005G000082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge8 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge10 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge9.trans hBridge8
  have hInt11 : (3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6062645081217239137662780894460088842862104264724060892071346054782055223387227909323759477179060043718601 : Int) * (1433944785183423754921 : Int) * (15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281 : Int) = (8693498298629394639099638764155587090387567387056351673059249573944227609957049433544524578416612130076602913337969215312985521 : Int) * 3136517218100737428756868176669144045250427194502940560129681977112331716050383927069466939473016053303312476716246113787849 * 5003680088582807047795369 := by decide +kernel
  have hBridge15 : (q11EdgeS005G000082P03LogP5 * (q11EdgeS005G000082P03LogY ^ 2)) = N3.frac (8693498298629394639099638764155587090387567387056351673059249573944227609957049433544524578416612130076602913337969215312985521) (15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8693498298629394639099638764155587090387567387056351673059249573944227609957049433544524578416612130076602913337969215312985521 : Int) * 15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281 = (8693498298629394639099638764155587090387567387056351673059249573944227609957049433544524578416612130076602913337969215312985521 : Int) * 15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G000082P03LogP5 * (q11EdgeS005G000082P03LogY ^ 2)) = q11EdgeS005G000082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03LogY ^ 2) 5 q11EdgeS005G000082P03LogP5 q11EdgeS005G000082P03LogP6 q11EdgeS005G000082P03LogP5_exact hBridge19
def q11EdgeS005G000082P03LogPositive : QI := ⟨((399676680581 : Rat) / 549755813888), ((199838340291 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082P03LogPositive_exact : logPos q11EdgeS005G000082P03LogArgument q11EdgeS005G000082P03LogK = q11EdgeS005G000082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G000082P03LogArgument q11EdgeS005G000082P03LogK q11EdgeS005G000082P03LogDown q11EdgeS005G000082P03LogUp q11EdgeS005G000082P03LogY q11EdgeS005G000082P03LogH0 q11EdgeS005G000082P03LogP6 q11EdgeS005G000082P03LogPositive
    q11EdgeS005G000082P03LogDown_exact q11EdgeS005G000082P03LogUp_exact q11EdgeS005G000082P03LogY_exact q11EdgeS005G000082P03LogH0_exact q11EdgeS005G000082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P03LogDown = N3.frac (1137379091187) (1099511627776) := by simp only [q11EdgeS005G000082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P03LogUp = N3.frac (284344772797) (274877906944) := by simp only [q11EdgeS005G000082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P03LogY = N3.frac (37867463411) (2236890718963) := by simp only [q11EdgeS005G000082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G000082P03LogH0 = N3.frac (10869070519018091125164024256267086433858535178195748605841345650551880161291701411886222751273999452477929118520769301478377932) (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785) := by simp only [q11EdgeS005G000082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P03LogP6 = N3.frac (8693498298629394639099638764155587090387567387056351673059249573944227609957049433544524578416612130076602913337969215312985521) (15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281) := by simp only [q11EdgeS005G000082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1137379091187 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G000082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2236890718963 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2236890718963 ≤ (37867463411 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G000082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37867463411 : Int) * (10869070519018091125164024256267086433858535178195748605841345650551880161291701411886222751273999452477929118520769301478377932 : Int) * (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 : Int) = (411584130190496345329212509897710382977712552410383875327451417293277313964970281712538580528863927902342014180636713967304504547639846052 : Int) * 2236890718963 * 10868032160719055190642548232158584116792730228952689040849348050694229396114580307295702945274000624695977731821792784274896785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0) = N3.frac (411584130190496345329212509897710382977712552410383875327451417293277313964970281712538580528863927902342014180636713967304504547639846052) (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (411584130190496345329212509897710382977712552410383875327451417293277313964970281712538580528863927902342014180636713967304504547639846052 : Int) * (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 : Int) = (823168260380992690658425019795420765955425104820767750654902834586554627929940563425077161057727855804684028361273427934609009095279692104 : Int) * 1 * 24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) = N3.frac (823168260380992690658425019795420765955425104820767750654902834586554627929940563425077161057727855804684028361273427934609009095279692104) (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (35106050946905544619214318195424930771628952529052794011592786144037216516866666101757679415641358499775291564689390961666741923525858697342686050306987206201603 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37867463411 : Int) * (8693498298629394639099638764155587090387567387056351673059249573944227609957049433544524578416612130076602913337969215312985521 : Int) * (35106050946905544619214318195424930771628952529052794011592786144037216516866666101757679415641358499775291564689390961666741923525858697342686050306987206201603 : Int) = (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131 : Int) * 2236890718963 * 15694128751707797390627694181459990874209073148467263017011996854579761167351920719802360842230328843765842336578055750840696293445958215449230671281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) = N3.frac (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131) (35106050946905544619214318195424930771628952529052794011592786144037216516866666101757679415641358499775291564689390961666741923525858697342686050306987206201603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2236890718963 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (37867463411 : Int) * (37867463411 : Int) * (5003680088582807047795369 : Int) = (1433944785183423754921 : Int) * 2236890718963 * 2236890718963 := by decide +kernel
  have hBridge36 : (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) = N3.frac (1433944785183423754921) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G000082P03LogY ^ 2) = (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogY) := pow_two q11EdgeS005G000082P03LogY
  have hBridge38 : (q11EdgeS005G000082P03LogY ^ 2) = N3.frac (1433944785183423754921) (5003680088582807047795369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5003680088582807047795369 - (1433944785183423754921 : Int) * 1) * (5003680088582807047795369 : Int) = (5002246143797623624040448 : Int) * 1 * 5003680088582807047795369 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2)) = N3.frac (5002246143797623624040448) (5003680088582807047795369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (35106050946905544619214318195424930771628952529052794011592786144037216516866666101757679415641358499775291564689390961666741923525858697342686050306987206201603 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5003680088582807047795369 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (35095990323965528355064062376687090105406663441375985299167077044105886190597517554212268633599371657012326403695860024713726857717073383403557309209393261182976 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5002246143797623624040448 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131 : Int) * 5003680088582807047795369 * (35095990323965528355064062376687090105406663441375985299167077044105886190597517554212268633599371657012326403695860024713726857717073383403557309209393261182976 : Int) = (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131 : Int) * 35106050946905544619214318195424930771628952529052794011592786144037216516866666101757679415641358499775291564689390961666741923525858697342686050306987206201603 * (5002246143797623624040448 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))) = N3.frac (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131) (35095990323965528355064062376687090105406663441375985299167077044105886190597517554212268633599371657012326403695860024713726857717073383403557309209393261182976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (35095990323965528355064062376687090105406663441375985299167077044105886190597517554212268633599371657012326403695860024713726857717073383403557309209393261182976 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131 : Int) * (17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488 : Int) = (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131 : Int) * 1 * 35095990323965528355064062376687090105406663441375985299167077044105886190597517554212268633599371657012326403695860024713726857717073383403557309209393261182976 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2)))) = N3.frac (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131) (17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G000082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G000082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G000082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G000082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((284344772797 : Int) * 1099511627776 - (1137379091187 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G000082P03LogUp - q11EdgeS005G000082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1137379091187 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1137379091187 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1137379091187 : Int) = (1 : Int) * 1099511627776 * (1137379091187 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G000082P03LogUp - q11EdgeS005G000082P03LogDown) / q11EdgeS005G000082P03LogDown) = N3.frac (1) (1137379091187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((823168260380992690658425019795420765955425104820767750654902834586554627929940563425077161057727855804684028361273427934609009095279692104 : Int) * 17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488 - (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131 : Int) * 24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955) * (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) = (686281709364569808065862640852094914769994672129038409430139288981003401052641700579858178192211066352003418072112485751578443411063761506823476830130688466059127 : Int) * 24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 * 17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) = N3.frac (686281709364569808065862640852094914769994672129038409430139288981003401052641700579858178192211066352003418072112485751578443411063761506823476830130688466059127) (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G000082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((686281709364569808065862640852094914769994672129038409430139288981003401052641700579858178192211066352003418072112485751578443411063761506823476830130688466059127 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640) * (1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 : Int) = (1405233698165770551937004763594457655794963631172063510105133937250890853605735884143008133934917196647426871524906135104324383101219066770356758462839820432487734322289309573063 : Int) * 20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) + ((q11EdgeS005G000082P03LogK : Rat) * L2.lo)) = N3.frac (1405233698165770551937004763594457655794963631172063510105133937250890853605735884143008133934917196647426871524906135104324383101219066770356758462839820432487734322289309573063) (1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((823168260380992690658425019795420765955425104820767750654902834586554627929940563425077161057727855804684028361273427934609009095279692104 : Int) * 17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488 + (329200728736939352945185120884978952456475157838653271974719767676450377974704548706265560512581260150254533448001553137908860129640272131 : Int) * 24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955) * (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) = (686281709364569808066623094535477244675298049758282710810313746595610690110903303243190778565332633859514891516896548462525531383328645094572046297030157494681737 : Int) * 24310600273703853732450486744971619862444602683493684187097669037287237365149992862313686435494435900407496761829088065008279430031267233955 * 17547995161982764177532031188343545052703331720687992649583538522052943095298758777106134316799685828506163201847930012356863428858536691701778654604696630591488 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) = N3.frac (686281709364569808066623094535477244675298049758282710810313746595610690110903303243190778565332633859514891516896548462525531383328645094572046297030157494681737) (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1137379091187 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((686281709364569808066623094535477244675298049758282710810313746595610690110903303243190778565332633859514891516896548462525531383328645094572046297030157494681737 : Int) * 1137379091187 + (1 : Int) * 20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640) * (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) = (686281709382389666519390958099431143258156221450202683015082892213724709724425306706274883862957502404990717143728507786733631117637250043259203720351434206904457 : Int) * 20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 * 1137379091187 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) + ((q11EdgeS005G000082P03LogUp - q11EdgeS005G000082P03LogDown) / q11EdgeS005G000082P03LogDown)) = N3.frac (686281709382389666519390958099431143258156221450202683015082892213724709724425306706274883862957502404990717143728507786733631117637250043259203720351434206904457) (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G000082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((686281709382389666519390958099431143258156221450202683015082892213724709724425306706274883862957502404990717143728507786733631117637250043259203720351434206904457 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640) * (1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 : Int) = (1405233698167469986071850139767422354692631615690467618927080648921777459839528436434819872420808205257250564247943822326526665644850415161003493096338236915390345515571286712377 : Int) * 20267934412090092625049496022536794535872348137394631510268986992971149275070066387557585135903637131924618498134359164272177260331609878915554346068424608333168640 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) + ((q11EdgeS005G000082P03LogUp - q11EdgeS005G000082P03LogDown) / q11EdgeS005G000082P03LogDown)) + ((q11EdgeS005G000082P03LogK : Rat) * L2.hi)) = N3.frac (1405233698167469986071850139767422354692631615690467618927080648921777459839528436434819872420808205257250564247943822326526665644850415161003493096338236915390345515571286712377) (1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (799353361162 : Int) * 1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 ≤ (1405233698165770551937004763594457655794963631172063510105133937250890853605735884143008133934917196647426871524906135104324383101219066770356758462839820432487734322289309573063 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1405233698165770551937004763594457655794963631172063510105133937250890853605735884143008133934917196647426871524906135104324383101219066770356758462839820432487734322289309573063 : Int) * 1099511627776 < ((799353361162 : Int)+1) * 1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) + ((q11EdgeS005G000082P03LogK : Rat) * L2.lo))) = N3.frac (799353361162) 1099511627776 := root129_rdn_cert (799353361162 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((799353361164 : Int)-1) * 1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 < (1405233698167469986071850139767422354692631615690467618927080648921777459839528436434819872420808205257250564247943822326526665644850415161003493096338236915390345515571286712377 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1405233698167469986071850139767422354692631615690467618927080648921777459839528436434819872420808205257250564247943822326526665644850415161003493096338236915390345515571286712377 : Int) * 1099511627776 ≤ (799353361164 : Int) * 1932900849541672956948232271436385587298617185344184065844439219758143355853087080722578538503993714516126489461360851695268369706307399646335062605707608064000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) + ((q11EdgeS005G000082P03LogUp - q11EdgeS005G000082P03LogDown) / q11EdgeS005G000082P03LogDown)) + ((q11EdgeS005G000082P03LogK : Rat) * L2.hi))) = N3.frac (799353361164) 1099511627776 := root129_rup_cert (799353361164 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G000082P03LogPositive.lo = N3.frac (399676680581) (549755813888) := by simp only [q11EdgeS005G000082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G000082P03LogPositive.hi = N3.frac (199838340291) (274877906944) := by simp only [q11EdgeS005G000082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (799353361162 : Int) * 549755813888 = (399676680581 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) + ((q11EdgeS005G000082P03LogK : Rat) * L2.lo))) = q11EdgeS005G000082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (799353361164 : Int) * 274877906944 = (199838340291 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G000082P03LogY * q11EdgeS005G000082P03LogP6) / ((1 : Rat) - (q11EdgeS005G000082P03LogY ^ 2))))) + ((q11EdgeS005G000082P03LogUp - q11EdgeS005G000082P03LogDown) / q11EdgeS005G000082P03LogDown)) + ((q11EdgeS005G000082P03LogK : Rat) * L2.hi))) = q11EdgeS005G000082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G000082P03LogValue : QI := ⟨((399676680581 : Rat) / 549755813888), ((199838340291 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082P03LogValue_exact : logI q11EdgeS005G000082P03LogArgument = q11EdgeS005G000082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G000082P03LogArgument q11EdgeS005G000082P03LogK q11EdgeS005G000082P03LogPositive q11EdgeS005G000082P03LogValue q11EdgeS005G000082P03LogK_exact q11EdgeS005G000082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P03LogArgument = N3.frac (27312703139242075692414779889919090347681) (13201682236058775706546389797671126562500) := by simp only [q11EdgeS005G000082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (13201682236058775706546389797671126562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 13201682236058775706546389797671126562500 < (27312703139242075692414779889919090347681 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G000082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P03LogPositive.lo = N3.frac (399676680581) (549755813888) := by simp only [q11EdgeS005G000082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G000082P03LogPositive.hi = N3.frac (199838340291) (274877906944) := by simp only [q11EdgeS005G000082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G000082P03LogValue.lo = N3.frac (399676680581) (549755813888) := by simp only [q11EdgeS005G000082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G000082P03LogValue.hi = N3.frac (199838340291) (274877906944) := by simp only [q11EdgeS005G000082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (399676680581 : Int) * 549755813888 = (399676680581 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G000082P03LogPositive.lo = q11EdgeS005G000082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (199838340291 : Int) * 274877906944 = (199838340291 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G000082P03LogPositive.hi = q11EdgeS005G000082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G000082P03AtanMagnitude : Rat := ((36888333558433815653 : Rat) / 40914491815625000000)
def q11EdgeS005G000082P03AtanReduced : Rat := ((36888333558433815653 : Rat) / 40914491815625000000)
def q11EdgeS005G000082P03AtanRatio : Rat := ((24809858786860262612 : Rat) / 274322967937801446959)
def q11EdgeS005G000082P03AtanDown : Rat := ((99440190607 : Rat) / 1099511627776)
def q11EdgeS005G000082P03AtanUp : Rat := ((6215011913 : Rat) / 68719476736)
def q11EdgeS005G000082P03AtanIndex : Nat := 3
theorem q11EdgeS005G000082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G000082P03AtanArgument = q11EdgeS005G000082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G000082P03AtanArgument = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (40914491815625000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 40914491815625000000 ≤ (36888333558433815653 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G000082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P03AtanMagnitude = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36888333558433815653 : Int) * 40914491815625000000 = (36888333558433815653 : Int) * 40914491815625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P03AtanArgument = q11EdgeS005G000082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082P03AtanMagnitude = q11EdgeS005G000082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G000082P03AtanMagnitude = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (40914491815625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (36888333558433815653 : Int) * 1 ≤ (1 : Int) * 40914491815625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G000082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082P03AtanReduced = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36888333558433815653 : Int) * 40914491815625000000 = (36888333558433815653 : Int) * 40914491815625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G000082P03AtanMagnitude = q11EdgeS005G000082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G000082P03AtanIndex_exact : atIdx q11EdgeS005G000082P03AtanReduced = q11EdgeS005G000082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G000082P03AtanReduced = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (40914491815625000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 40914491815625000000 ≤ (36888333558433815653 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (40914491815625000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 40914491815625000000 ≤ (36888333558433815653 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (40914491815625000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 40914491815625000000 ≤ (36888333558433815653 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G000082P03AtanIndex]
theorem q11EdgeS005G000082P03AtanRatio_exact : (q11EdgeS005G000082P03AtanReduced - (q11EdgeS005G000082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082P03AtanReduced * ((q11EdgeS005G000082P03AtanIndex : Rat) / 4)) = q11EdgeS005G000082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G000082P03AtanReduced = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G000082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G000082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G000082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((36888333558433815653 : Int) * 4 - (3 : Int) * 40914491815625000000) * (40914491815625000000 : Int) = (6202464696715065653 : Int) * 40914491815625000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G000082P03AtanReduced - ((q11EdgeS005G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (6202464696715065653) (40914491815625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36888333558433815653 : Int) * (3 : Int) * (163657967262500000000 : Int) = (110665000675301446959 : Int) * 40914491815625000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G000082P03AtanReduced * ((q11EdgeS005G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (110665000675301446959) (163657967262500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 163657967262500000000 + (110665000675301446959 : Int) * 1) * (163657967262500000000 : Int) = (274322967937801446959 : Int) * 1 * 163657967262500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G000082P03AtanReduced * ((q11EdgeS005G000082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (274322967937801446959) (163657967262500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (40914491815625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (163657967262500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274322967937801446959 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (274322967937801446959 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (6202464696715065653 : Int) * 163657967262500000000 * (274322967937801446959 : Int) = (24809858786860262612 : Int) * 40914491815625000000 * (274322967937801446959 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G000082P03AtanReduced - ((q11EdgeS005G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P03AtanReduced * ((q11EdgeS005G000082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24809858786860262612) (274322967937801446959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G000082P03AtanRatio = N3.frac (24809858786860262612) (274322967937801446959) := by simp only [q11EdgeS005G000082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (274322967937801446959 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (274322967937801446959 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (24809858786860262612 : Int) * 274322967937801446959 = (24809858786860262612 : Int) * 274322967937801446959 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082P03AtanReduced - ((q11EdgeS005G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082P03AtanReduced * ((q11EdgeS005G000082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082P03AtanDown_exact : rdn q11EdgeS005G000082P03AtanRatio = q11EdgeS005G000082P03AtanDown := by
  have hBridge1 : q11EdgeS005G000082P03AtanRatio = N3.frac (24809858786860262612) (274322967937801446959) := by simp only [q11EdgeS005G000082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (274322967937801446959 : Nat) := by decide +kernel
  have hInt3 : (99440190607 : Int) * 274322967937801446959 ≤ (24809858786860262612 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (24809858786860262612 : Int) * 1099511627776 < ((99440190607 : Int)+1) * 274322967937801446959 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G000082P03AtanRatio) = N3.frac (99440190607) 1099511627776 := root129_rdn_cert (99440190607 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (99440190607 : Int) * 1099511627776 = (99440190607 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G000082P03AtanRatio) = q11EdgeS005G000082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G000082P03AtanUp_exact : rup q11EdgeS005G000082P03AtanRatio = q11EdgeS005G000082P03AtanUp := by
  have hBridge1 : q11EdgeS005G000082P03AtanRatio = N3.frac (24809858786860262612) (274322967937801446959) := by simp only [q11EdgeS005G000082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (274322967937801446959 : Nat) := by decide +kernel
  have hInt3 : ((99440190608 : Int)-1) * 274322967937801446959 < (24809858786860262612 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (24809858786860262612 : Int) * 1099511627776 ≤ (99440190608 : Int) * 274322967937801446959 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G000082P03AtanRatio) = N3.frac (99440190608) 1099511627776 := root129_rup_cert (99440190608 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G000082P03AtanUp = N3.frac (6215011913) (68719476736) := by simp only [q11EdgeS005G000082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (99440190608 : Int) * 68719476736 = (6215011913 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G000082P03AtanRatio) = q11EdgeS005G000082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G000082P03AtanH0 : Rat := ((8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G000082P03AtanH1 : Rat := ((2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G000082P03AtanH2 : Rat := ((1217316559715114648775471314892223169894130427232605398865226327455623850213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G000082P03AtanH3 : Rat := ((143774342378221391088018793021925871596526480448639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G000082P03AtanH4 : Rat := ((13209188852189312502511895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G000082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082P03AtanP1 : Rat := ((9888351507956491028449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G000082P03AtanP2 : Rat := ((97779495544905410055106173132789425727345601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G000082P03AtanP3 : Rat := ((966878022218690407945833069468653798308332854816271600763346002849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G000082P03AtanP4 : Rat := ((9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G000082P03AtanP5 : Rat := ((94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G000082P03AtanP6 : Rat := ((934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G000082P03AtanH6_exact : hsum (-q11EdgeS005G000082P03AtanDown ^ 2) 6 0 = q11EdgeS005G000082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge8 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (-9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G000082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G000082P03AtanH5_exact : hsum (-q11EdgeS005G000082P03AtanDown ^ 2) 5 1 = q11EdgeS005G000082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge8 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (-9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9888351507956491028449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH6)) = q11EdgeS005G000082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P03AtanDown ^ 2) 5 0 q11EdgeS005G000082P03AtanH6 q11EdgeS005G000082P03AtanH5 q11EdgeS005G000082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_863fe35fe616bf77 : q11EdgeS005G000082P03AtanH4 = N3.frac (13209188852189312502511895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanH4_exact : hsum (-q11EdgeS005G000082P03AtanDown ^ 2) 4 2 = q11EdgeS005G000082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge8 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (-9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P03AtanH4 = N3.frac (13209188852189312502511895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_863fe35fe616bf77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9888351507956491028449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9888351507956491028449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH5) = N3.frac (-9888351507956491028449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9888351507956491028449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209188852189312502511895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH5)) = N3.frac (13209188852189312502511895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209188852189312502511895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209188852189312502511895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH5)) = q11EdgeS005G000082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P03AtanDown ^ 2) 4 1 q11EdgeS005G000082P03AtanH5 q11EdgeS005G000082P03AtanH4 q11EdgeS005G000082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7026badc1e88e93e : q11EdgeS005G000082P03AtanH3 = N3.frac (143774342378221391088018793021925871596526480448639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanH3_exact : hsum (-q11EdgeS005G000082P03AtanDown ^ 2) 3 3 = q11EdgeS005G000082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge8 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (-9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P03AtanH3 = N3.frac (143774342378221391088018793021925871596526480448639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7026badc1e88e93e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P03AtanH4 = N3.frac (13209188852189312502511895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_863fe35fe616bf77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9888351507956491028449 : Int) * (13209188852189312502511895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-130617102505428259163715059569449621344405900855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH4) = N3.frac (-130617102505428259163715059569449621344405900855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-130617102505428259163715059569449621344405900855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143774342378221391088018793021925871596526480448639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH4)) = N3.frac (143774342378221391088018793021925871596526480448639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143774342378221391088018793021925871596526480448639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143774342378221391088018793021925871596526480448639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH4)) = q11EdgeS005G000082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P03AtanDown ^ 2) 3 2 q11EdgeS005G000082P03AtanH4 q11EdgeS005G000082P03AtanH3 q11EdgeS005G000082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0eb166d06288bb84 : q11EdgeS005G000082P03AtanH2 = N3.frac (1217316559715114648775471314892223169894130427232605398865226327455623850213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanH2_exact : hsum (-q11EdgeS005G000082P03AtanDown ^ 2) 2 4 = q11EdgeS005G000082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge8 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (-9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P03AtanH2 = N3.frac (1217316559715114648775471314892223169894130427232605398865226327455623850213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0eb166d06288bb84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P03AtanH3 = N3.frac (143774342378221391088018793021925871596526480448639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7026badc1e88e93e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9888351507956491028449 : Int) * (143774342378221391088018793021925871596526480448639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1421691235261138325150770624523872314863182660439707822609354008032330911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH3) = N3.frac (-1421691235261138325150770624523872314863182660439707822609354008032330911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1421691235261138325150770624523872314863182660439707822609354008032330911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217316559715114648775471314892223169894130427232605398865226327455623850213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH3)) = N3.frac (1217316559715114648775471314892223169894130427232605398865226327455623850213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217316559715114648775471314892223169894130427232605398865226327455623850213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217316559715114648775471314892223169894130427232605398865226327455623850213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH3)) = q11EdgeS005G000082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P03AtanDown ^ 2) 2 3 q11EdgeS005G000082P03AtanH3 q11EdgeS005G000082P03AtanH2 q11EdgeS005G000082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1f3d98597baad02d : q11EdgeS005G000082P03AtanH1 = N3.frac (2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanH1_exact : hsum (-q11EdgeS005G000082P03AtanDown ^ 2) 1 5 = q11EdgeS005G000082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge8 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (-9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P03AtanH1 = N3.frac (2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f3d98597baad02d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P03AtanH2 = N3.frac (1217316559715114648775471314892223169894130427232605398865226327455623850213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0eb166d06288bb84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9888351507956491028449 : Int) * (1217316559715114648775471314892223169894130427232605398865226327455623850213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12037254038919361796046616014106982501068902509944151102197555339898283762370041722890125497709637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH2) = N3.frac (-12037254038919361796046616014106982501068902509944151102197555339898283762370041722890125497709637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12037254038919361796046616014106982501068902509944151102197555339898283762370041722890125497709637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH2)) = N3.frac (2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH2)) = q11EdgeS005G000082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P03AtanDown ^ 2) 1 4 q11EdgeS005G000082P03AtanH2 q11EdgeS005G000082P03AtanH1 q11EdgeS005G000082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_016718e1b79d92ef : q11EdgeS005G000082P03AtanH0 = N3.frac (8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanH0_exact : hsum (-q11EdgeS005G000082P03AtanDown ^ 2) 0 6 = q11EdgeS005G000082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge8 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (-9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082P03AtanH0 = N3.frac (8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_016718e1b79d92ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G000082P03AtanH1 = N3.frac (2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f3d98597baad02d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9888351507956491028449 : Int) * (2455027772449731783370203454611725709865054820811989798186635501694765499514269793553631084914035643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24276177575778370400775850370936432800618701820217375155131668561780766427396658816200913948619116822758525601928113007707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH1) = N3.frac (-24276177575778370400775850370936432800618701820217375155131668561780766427396658816200913948619116822758525601928113007707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24276177575778370400775850370936432800618701820217375155131668561780766427396658816200913948619116822758525601928113007707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH1)) = N3.frac (8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G000082P03AtanDown ^ 2)) * q11EdgeS005G000082P03AtanH1)) = q11EdgeS005G000082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G000082P03AtanDown ^ 2) 0 5 q11EdgeS005G000082P03AtanH1 q11EdgeS005G000082P03AtanH0 q11EdgeS005G000082P03AtanH1_exact hBridge33
theorem q11EdgeS005G000082P03AtanP0_exact : (q11EdgeS005G000082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G000082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1ef449b1089f72e4 : q11EdgeS005G000082P03AtanP1 = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanP1_exact : (q11EdgeS005G000082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G000082P03AtanP1 = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ef449b1089f72e4
  have hBridge2 : q11EdgeS005G000082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge10 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9888351507956491028449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P03AtanP0 * (q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9888351507956491028449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9888351507956491028449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P03AtanP0 * (q11EdgeS005G000082P03AtanDown ^ 2)) = q11EdgeS005G000082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03AtanDown ^ 2) 0 q11EdgeS005G000082P03AtanP0 q11EdgeS005G000082P03AtanP1 q11EdgeS005G000082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2211ef81e0b97185 : q11EdgeS005G000082P03AtanP2 = N3.frac (97779495544905410055106173132789425727345601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanP2_exact : (q11EdgeS005G000082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G000082P03AtanP2 = N3.frac (97779495544905410055106173132789425727345601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2211ef81e0b97185
  have hBridge2 : q11EdgeS005G000082P03AtanP1 = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1ef449b1089f72e4
  have hBridge3 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge10 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9888351507956491028449 : Int) * (9888351507956491028449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (97779495544905410055106173132789425727345601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P03AtanP1 * (q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (97779495544905410055106173132789425727345601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97779495544905410055106173132789425727345601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (97779495544905410055106173132789425727345601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P03AtanP1 * (q11EdgeS005G000082P03AtanDown ^ 2)) = q11EdgeS005G000082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03AtanDown ^ 2) 1 q11EdgeS005G000082P03AtanP1 q11EdgeS005G000082P03AtanP2 q11EdgeS005G000082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_124aadcb3ca89499 : q11EdgeS005G000082P03AtanP3 = N3.frac (966878022218690407945833069468653798308332854816271600763346002849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanP3_exact : (q11EdgeS005G000082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G000082P03AtanP3 = N3.frac (966878022218690407945833069468653798308332854816271600763346002849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_124aadcb3ca89499
  have hBridge2 : q11EdgeS005G000082P03AtanP2 = N3.frac (97779495544905410055106173132789425727345601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2211ef81e0b97185
  have hBridge3 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge10 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97779495544905410055106173132789425727345601 : Int) * (9888351507956491028449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (966878022218690407945833069468653798308332854816271600763346002849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P03AtanP2 * (q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (966878022218690407945833069468653798308332854816271600763346002849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (966878022218690407945833069468653798308332854816271600763346002849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (966878022218690407945833069468653798308332854816271600763346002849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P03AtanP2 * (q11EdgeS005G000082P03AtanDown ^ 2)) = q11EdgeS005G000082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03AtanDown ^ 2) 2 q11EdgeS005G000082P03AtanP2 q11EdgeS005G000082P03AtanP3 q11EdgeS005G000082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2c01b33e1328461d : q11EdgeS005G000082P03AtanP4 = N3.frac (9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanP4_exact : (q11EdgeS005G000082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G000082P03AtanP4 = N3.frac (9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2c01b33e1328461d
  have hBridge2 : q11EdgeS005G000082P03AtanP3 = N3.frac (966878022218690407945833069468653798308332854816271600763346002849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_124aadcb3ca89499
  have hBridge3 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge10 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (966878022218690407945833069468653798308332854816271600763346002849 : Int) * (9888351507956491028449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P03AtanP3 * (q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P03AtanP3 * (q11EdgeS005G000082P03AtanDown ^ 2)) = q11EdgeS005G000082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03AtanDown ^ 2) 3 q11EdgeS005G000082P03AtanP3 q11EdgeS005G000082P03AtanP4 q11EdgeS005G000082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fcfe3e32bf3f73cb : q11EdgeS005G000082P03AtanP5 = N3.frac (94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanP5_exact : (q11EdgeS005G000082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G000082P03AtanP5 = N3.frac (94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcfe3e32bf3f73cb
  have hBridge2 : q11EdgeS005G000082P03AtanP4 = N3.frac (9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2c01b33e1328461d
  have hBridge3 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge10 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9560829749016176932834313467936839709863624369091559000239366623988179795170473294051201 : Int) * (9888351507956491028449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P03AtanP4 * (q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P03AtanP4 * (q11EdgeS005G000082P03AtanDown ^ 2)) = q11EdgeS005G000082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03AtanDown ^ 2) 4 q11EdgeS005G000082P03AtanP4 q11EdgeS005G000082P03AtanP5 q11EdgeS005G000082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fda6ee84dff8729b : q11EdgeS005G000082P03AtanP6 = N3.frac (934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanP6_exact : (q11EdgeS005G000082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G000082P03AtanP6 = N3.frac (934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fda6ee84dff8729b
  have hBridge2 : q11EdgeS005G000082P03AtanP5 = N3.frac (94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcfe3e32bf3f73cb
  have hBridge3 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99440190607 : Int) * (99440190607 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9888351507956491028449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G000082P03AtanDown ^ 2) = (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanDown) := pow_two q11EdgeS005G000082P03AtanDown
  have hBridge10 : (q11EdgeS005G000082P03AtanDown ^ 2) = N3.frac (9888351507956491028449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94540845265999392820633098982408488011311172394850762503323358353022734047115720085436575707815029038153617249 : Int) * (9888351507956491028449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G000082P03AtanP5 * (q11EdgeS005G000082P03AtanDown ^ 2)) = N3.frac (934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082P03AtanP5 * (q11EdgeS005G000082P03AtanDown ^ 2)) = q11EdgeS005G000082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082P03AtanDown ^ 2) 5 q11EdgeS005G000082P03AtanP5 q11EdgeS005G000082P03AtanP6 q11EdgeS005G000082P03AtanP5_exact hBridge19
def q11EdgeS005G000082P03AtanSeries : QI := ⟨((13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273 : Rat) / (45045 * 2 ^ 520)), ((13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G000082P03AtanShifted : QI := ⟨((10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G000082P03AtanPositive : QI := ⟨((10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G000082P03AtanValue : QI := ⟨((806707342955 : Rat) / 1099511627776), ((806707342957 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8ffa6f2028b951a3 : q11EdgeS005G000082P03AtanSeries.lo = N3.frac (13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff89c8baf7127725 : q11EdgeS005G000082P03AtanSeries.hi = N3.frac (13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanSeries_exact : atser q11EdgeS005G000082P03AtanRatio = q11EdgeS005G000082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G000082P03AtanRatio q11EdgeS005G000082P03AtanDown q11EdgeS005G000082P03AtanUp q11EdgeS005G000082P03AtanH0 q11EdgeS005G000082P03AtanP6 q11EdgeS005G000082P03AtanSeries
    q11EdgeS005G000082P03AtanDown_exact q11EdgeS005G000082P03AtanUp_exact q11EdgeS005G000082P03AtanH0_exact q11EdgeS005G000082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P03AtanDown = N3.frac (99440190607) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082P03AtanUp = N3.frac (6215011913) (68719476736) := by simp only [q11EdgeS005G000082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G000082P03AtanH0 = N3.frac (8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_016718e1b79d92ef
  have hBridge7 : q11EdgeS005G000082P03AtanP6 = N3.frac (934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fda6ee84dff8729b
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99440190607 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G000082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (99440190607 : Int) * (8923219649995359892756984080619499711751811870333042096803103001851563243860958080575520235167058469102645965283641951540133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (887326662823666414401317575707267705977581730263522874676255507853173322890448894138066596443197758655080735035844860480292282730130731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanH0) = N3.frac (887326662823666414401317575707267705977581730263522874676255507853173322890448894138066596443197758655080735035844860480292282730130731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99440190607 : Int) * (934853109849526382177905817227596038749214174653525446468751367217088995031544229406820455279926770512603928873012696865545516116801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (92961971432983612532446082249206254393620015399012758581377411025359180813618834149765160618862437600775281783029453274640957573688881915088207 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanP6) = N3.frac (92961971432983612532446082249206254393620015399012758581377411025359180813618834149765160618862437600775281783029453274640957573688881915088207) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (92961971432983612532446082249206254393620015399012758581377411025359180813618834149765160618862437600775281783029453274640957573688881915088207 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (92961971432983612532446082249206254393620015399012758581377411025359180813618834149765160618862437600775281783029453274640957573688881915088207 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanP6) / (13 : Rat)) = N3.frac (92961971432983612532446082249206254393620015399012758581377411025359180813618834149765160618862437600775281783029453274640957573688881915088207) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((887326662823666414401317575707267705977581730263522874676255507853173322890448894138066596443197758655080735035844860480292282730130731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (92961971432983612532446082249206254393620015399012758581377411025359180813618834149765160618862437600775281783029453274640957573688881915088207 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanH0) - ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanP6) / (13 : Rat))) = N3.frac (13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((887326662823666414401317575707267705977581730263522874676255507853173322890448894138066596443197758655080735035844860480292282730130731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (92961971432983612532446082249206254393620015399012758581377411025359180813618834149765160618862437600775281783029453274640957573688881915088207 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13945257470560512265258036533755922168814351286787846307600502820767342464122574714796390628485714703119620778531624501848651495160994579981993578000962690867783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanH0) + ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanP6) / (13 : Rat))) = N3.frac (13945257470560512265258036533755922168814351286787846307600502820767342464122574714796390628485714703119620778531624501848651495160994579981993578000962690867783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((6215011913 : Int) * 1099511627776 - (99440190607 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082P03AtanUp - q11EdgeS005G000082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13945257470560512265258036533755922168814351286787846307600502820767342464122574714796390628485714703119620778531624501848651495160994579981993578000962690867783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanH0) + ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P03AtanUp - q11EdgeS005G000082P03AtanDown)) = N3.frac (13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G000082P03AtanSeries.lo = N3.frac (13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ffa6f2028b951a3
  have hBridge52 : q11EdgeS005G000082P03AtanSeries.hi = N3.frac (13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff89c8baf7127725
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanH0) - ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanP6) / (13 : Rat))) = q11EdgeS005G000082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanH0) + ((q11EdgeS005G000082P03AtanDown * q11EdgeS005G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G000082P03AtanUp - q11EdgeS005G000082P03AtanDown)) = q11EdgeS005G000082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_167974a3a86d6f3e : q11EdgeS005G000082P03AtanShifted.lo = N3.frac (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e1fe0cf826df816 : q11EdgeS005G000082P03AtanShifted.hi = N3.frac (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanShifted_exact : atanS q11EdgeS005G000082P03AtanReduced = q11EdgeS005G000082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G000082P03AtanReduced q11EdgeS005G000082P03AtanRatio q11EdgeS005G000082P03AtanIndex q11EdgeS005G000082P03AtanSeries q11EdgeS005G000082P03AtanShifted
    q11EdgeS005G000082P03AtanIndex_exact q11EdgeS005G000082P03AtanRatio_exact q11EdgeS005G000082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082P03AtanSeries.lo = N3.frac (13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ffa6f2028b951a3
  have hBridge9 : q11EdgeS005G000082P03AtanSeries.hi = N3.frac (13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff89c8baf7127725
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13945257470559868038796005957321072317464364287444898520893787662350373518664168975673352249965056830556532061839051129145895101049801318146007914049291129593273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G000082P03AtanSeries.lo) = N3.frac (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13945257470701131428707020403818506216030384463030291910936846446257793189368899584771526970844033891532115774372518905961015256489320034046467118812584531845703 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G000082P03AtanSeries.hi) = N3.frac (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G000082P03AtanShifted.lo = N3.frac (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_167974a3a86d6f3e
  have hBridge21 : q11EdgeS005G000082P03AtanShifted.hi = N3.frac (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e1fe0cf826df816
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G000082P03AtanSeries.lo) = q11EdgeS005G000082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G000082P03AtanSeries.hi) = q11EdgeS005G000082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G000082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_078e80786e66c0f0 : q11EdgeS005G000082P03AtanPositive.lo = N3.frac (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cada9f8c905505a : q11EdgeS005G000082P03AtanPositive.hi = N3.frac (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082P03AtanPositive_exact : atanP q11EdgeS005G000082P03AtanMagnitude = q11EdgeS005G000082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082P03AtanMagnitude q11EdgeS005G000082P03AtanReduced q11EdgeS005G000082P03AtanShifted q11EdgeS005G000082P03AtanPositive
    q11EdgeS005G000082P03AtanReduced_exact q11EdgeS005G000082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P03AtanMagnitude = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (40914491815625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (36888333558433815653 : Int) * 1 ≤ (1 : Int) * 40914491815625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P03AtanShifted.lo = N3.frac (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_167974a3a86d6f3e
  have hBridge10 : q11EdgeS005G000082P03AtanShifted.hi = N3.frac (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e1fe0cf826df816
  have hBridge11 : q11EdgeS005G000082P03AtanPositive.lo = N3.frac (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_078e80786e66c0f0
  have hBridge12 : q11EdgeS005G000082P03AtanPositive.hi = N3.frac (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cada9f8c905505a
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G000082P03AtanShifted.lo = q11EdgeS005G000082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G000082P03AtanShifted.hi = q11EdgeS005G000082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G000082P03AtanValue_exact : atanI q11EdgeS005G000082P03AtanArgument = q11EdgeS005G000082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G000082P03AtanArgument q11EdgeS005G000082P03AtanMagnitude q11EdgeS005G000082P03AtanPositive q11EdgeS005G000082P03AtanValue
    q11EdgeS005G000082P03AtanMagnitude_exact q11EdgeS005G000082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P03AtanArgument = N3.frac (36888333558433815653) (40914491815625000000) := by simp only [q11EdgeS005G000082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (40914491815625000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 40914491815625000000 ≤ (36888333558433815653 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G000082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082P03AtanPositive.lo = N3.frac (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_078e80786e66c0f0
  have hBridge10 : q11EdgeS005G000082P03AtanPositive.hi = N3.frac (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cada9f8c905505a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (806707342955 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1006408139151170651017490177390815723895663881714290111003139235077671094112472508848716650626770685897015456040118353418502098621735117765591290061123500151779390051355459584 rfl
  have hInt13 : (10818339511346266686323304469966294661420047870724771682186988566267519270781774570727815714008822019062189249864366845334002488377387305484909883702346383923375006688867669609 : Int) * 1099511627776 < ((806707342955 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13738579854117000402456922811969104657264200214686695233224346732511363591792384023622973480255264589989153612612475986442517033489205635243127062465220691848220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS005G000082P03AtanPositive.lo) = N3.frac (806707342955) 1099511627776 := root129_rdn_cert (806707342955 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((806707342957 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1073960196028473772608264435403269072495949947715186041739088909418879506244399494124225278179797121804178234382122218131316568580778781701966451918494361457545094519718936575 rfl
  have hInt17 : (10818339511359738613018711083487653681259496803022736166285328566463489545400668900977380945067615160370927392072491519847780823148813825215058226286767257599932423466686982551 : Int) * 1099511627776 ≤ (806707342957 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13671027797239697280866148553956651308663914148685799302488397058170155179660457038347464852702238154081990834270472121729702563530161971306751900607849830542454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS005G000082P03AtanPositive.hi) = N3.frac (806707342957) 1099511627776 := root129_rup_cert (806707342957 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G000082P03AtanValue.lo = N3.frac (806707342955) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G000082P03AtanValue.hi = N3.frac (806707342957) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (806707342955 : Int) * 1099511627776 = (806707342955 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G000082P03AtanPositive.lo) = q11EdgeS005G000082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (806707342957 : Int) * 1099511627776 = (806707342957 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G000082P03AtanPositive.hi) = q11EdgeS005G000082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G000082P03 : EV := ⟨⟨((187737996617 : Rat) / 1099511627776), ((93868998311 : Rat) / 549755813888)⟩, ⟨((399676680581 : Rat) / 1099511627776), ((199838340291 : Rat) / 549755813888)⟩, ⟨((806707342955 : Rat) / 1099511627776), ((806707342957 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G000082P03AtU_exact : edge q11EdgeS005G000082P03U q11EdgeS005G000082Y = q11EdgeS005G000082P03 := by
  refine q11Edge082_exact q11EdgeS005G000082P03U q11EdgeS005G000082Y q11EdgeS005G000082P03LogArgument q11EdgeS005G000082P03AtanArgument q11EdgeS005G000082P03LogValue q11EdgeS005G000082P03AtanValue q11EdgeS005G000082P03
    q11EdgeS005G000082P03LogArgument_exact q11EdgeS005G000082P03AtanArgument_exact q11EdgeS005G000082P03LogValue_exact q11EdgeS005G000082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G000082P03U = N3.frac (110665000675301446959) (114898573690271611250) := by simp only [q11EdgeS005G000082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G000082Y = N3.frac (98194780357500000) (91918858952217289) := by simp only [q11EdgeS005G000082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (114898573690271611250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 114898573690271611250 ≤ (110665000675301446959 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G000082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91918858952217289 ≤ (98194780357500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G000082P03LogValue.lo = N3.frac (399676680581) (549755813888) := by simp only [q11EdgeS005G000082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G000082P03LogValue.hi = N3.frac (199838340291) (274877906944) := by simp only [q11EdgeS005G000082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (399676680581 : Int) * (1099511627776 : Int) = (399676680581 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.lo) = N3.frac (399676680581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (199838340291 : Int) * (549755813888 : Int) = (199838340291 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.hi) = N3.frac (199838340291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G000082P03AtanValue.lo = N3.frac (806707342955) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G000082P03AtanValue.hi = N3.frac (806707342957) (1099511627776) := by simp only [q11EdgeS005G000082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((399676680581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-699834947195 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.lo) - (1 : Rat)) = N3.frac (-699834947195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (114898573690271611250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25266463557466245308209954816000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (110665000675301446959 : Int) * (-699834947195 : Int) * (25266463557466245308209954816000 : Int) = (-15489446980786845494651771666001 : Int) * 114898573690271611250 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.lo) - (1 : Rat))) = N3.frac (-15489446980786845494651771666001) (25266463557466245308209954816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (98194780357500000 : Int) * (806707342955 : Int) * (3158307944683280663526244352 : Int) = (2475451573570270312700390625 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G000082Y * q11EdgeS005G000082P03AtanValue.lo) = N3.frac (2475451573570270312700390625) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25266463557466245308209954816000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25266463557466245308209954816000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-15489446980786845494651771666001 : Int) * 3158307944683280663526244352 + (2475451573570270312700390625 : Int) * 25266463557466245308209954816000) * (25266463557466245308209954816000 : Int) = (4314165607775317006951353333999 : Int) * 25266463557466245308209954816000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P03AtanValue.lo)) = N3.frac (4314165607775317006951353333999) (25266463557466245308209954816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((199838340291 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-349917473597 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.hi) - (1 : Rat)) = N3.frac (-349917473597) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (114898573690271611250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (110665000675301446959 : Int) * (-349917473597 : Int) * (63166158893665613270524887040000 : Int) = (-38723617451911781236291778441523 : Int) * 114898573690271611250 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.hi) - (1 : Rat))) = N3.frac (-38723617451911781236291778441523) (63166158893665613270524887040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (98194780357500000 : Int) * (806707342957 : Int) * (3158307944683280663526244352 : Int) = (2475451573576407486472734375 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G000082Y * q11EdgeS005G000082P03AtanValue.hi) = N3.frac (2475451573576407486472734375) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (63166158893665613270524887040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-38723617451911781236291778441523 : Int) * 3158307944683280663526244352 + (2475451573576407486472734375 : Int) * 63166158893665613270524887040000) * (63166158893665613270524887040000 : Int) = (10785414019616368493162909058477 : Int) * 63166158893665613270524887040000 * 3158307944683280663526244352 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P03AtanValue.hi)) = N3.frac (10785414019616368493162909058477) (63166158893665613270524887040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25266463557466245308209954816000 : Nat) := by decide +kernel
  have hInt79 : (187737996617 : Int) * 25266463557466245308209954816000 ≤ (4314165607775317006951353333999 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4314165607775317006951353333999 : Int) * 1099511627776 < ((187737996617 : Int)+1) * 25266463557466245308209954816000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P03AtanValue.lo))) = N3.frac (187737996617) 1099511627776 := root129_rdn_cert (187737996617 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (63166158893665613270524887040000 : Nat) := by decide +kernel
  have hInt83 : ((187737996622 : Int)-1) * 63166158893665613270524887040000 < (10785414019616368493162909058477 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (10785414019616368493162909058477 : Int) * 1099511627776 ≤ (187737996622 : Int) * 63166158893665613270524887040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P03AtanValue.hi))) = N3.frac (187737996622) 1099511627776 := root129_rup_cert (187737996622 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G000082P03.g.lo = N3.frac (187737996617) (1099511627776) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (187737996617 : Int) * 1099511627776 = (187737996617 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P03AtanValue.lo))) = q11EdgeS005G000082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G000082P03.g.hi = N3.frac (93868998311) (549755813888) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (187737996622 : Int) * 549755813888 = (93868998311 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G000082Y * q11EdgeS005G000082P03AtanValue.hi))) = q11EdgeS005G000082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G000082P03.l.lo = N3.frac (399676680581) (1099511627776) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (399676680581 : Int) * 1099511627776 = (399676680581 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.lo) = q11EdgeS005G000082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G000082P03.l.hi = N3.frac (199838340291) (549755813888) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (199838340291 : Int) * 549755813888 = (199838340291 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G000082P03LogValue.hi) = q11EdgeS005G000082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G000082P03.a.lo = N3.frac (806707342955) (1099511627776) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (806707342955 : Int) * 1099511627776 = (806707342955 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G000082P03AtanValue.lo = q11EdgeS005G000082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G000082P03.a.hi = N3.frac (806707342957) (1099511627776) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (806707342957 : Int) * 1099511627776 = (806707342957 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G000082P03AtanValue.hi = q11EdgeS005G000082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G000082P03_exact : edge (q11EdgeS005G000082X - pinnedEdge 3) q11EdgeS005G000082Y = q11EdgeS005G000082P03 := by
  rw [q11EdgeS005G000082P03U_exact]
  exact q11EdgeS005G000082P03AtU_exact

end Li2Lean.P0.Q11Data
end
