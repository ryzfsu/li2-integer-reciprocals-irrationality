/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G038.Coordinates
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

def q11EdgeS005G038082P03U : Rat := ((-178013483102486537541441 : Rat) / 230666177247789651111250)
def q11EdgeS005G038082P03LogArgument : Rat := ((32066299453421489311412987039301695452792356481 : Rat) / 53206885326108712105391389580334998359876562500)
def q11EdgeS005G038082P03AtanArgument : Rat := ((-178013483102486537541441 : Rat) / 19429340882856250000000)
theorem q11EdgeS005G038082P03U_exact : q11EdgeS005G038082X - pinnedEdge 3 = q11EdgeS005G038082P03U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (230666177247789651111250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (20 : Int) * 922664708991158604445000) * (230666177247789651111250 : Int) = (-178013483102486537541441 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 3) = N3.frac (-178013483102486537541441) (230666177247789651111250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P03U = N3.frac (-178013483102486537541441) (230666177247789651111250) := by simp only [q11EdgeS005G038082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (230666177247789651111250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (230666177247789651111250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-178013483102486537541441 : Int) * 230666177247789651111250 = (-178013483102486537541441 : Int) * 230666177247789651111250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 3) = q11EdgeS005G038082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P03LogArgument_exact : q11EdgeS005G038082P03U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P03LogArgument := by
  have hBridge1 : q11EdgeS005G038082P03U = N3.frac (-178013483102486537541441) (230666177247789651111250) := by simp only [q11EdgeS005G038082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (230666177247789651111250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (230666177247789651111250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178013483102486537541441 : Int) * (-178013483102486537541441 : Int) * (53206885326108712105391389580334998359876562500 : Int) = (31688800166279260027227828875239195452792356481 : Int) * 230666177247789651111250 * 230666177247789651111250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P03U * q11EdgeS005G038082P03U) = N3.frac (31688800166279260027227828875239195452792356481) (53206885326108712105391389580334998359876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03U ^ 2) = (q11EdgeS005G038082P03U * q11EdgeS005G038082P03U) := pow_two q11EdgeS005G038082P03U
  have hBridge8 : (q11EdgeS005G038082P03U ^ 2) = N3.frac (31688800166279260027227828875239195452792356481) (53206885326108712105391389580334998359876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((31688800166279260027227828875239195452792356481 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 53206885326108712105391389580334998359876562500) * (53206885326108712105391389580334998359876562500 : Int) = (32066299453421489311412987039301695452792356481 : Int) * 53206885326108712105391389580334998359876562500 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P03U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (32066299453421489311412987039301695452792356481) (53206885326108712105391389580334998359876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P03LogArgument = N3.frac (32066299453421489311412987039301695452792356481) (53206885326108712105391389580334998359876562500) := by simp only [q11EdgeS005G038082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32066299453421489311412987039301695452792356481 : Int) * 53206885326108712105391389580334998359876562500 = (32066299453421489311412987039301695452792356481 : Int) * 53206885326108712105391389580334998359876562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P03U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P03AtanArgument_exact : q11EdgeS005G038082P03U / q11EdgeS005G038082Y = q11EdgeS005G038082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P03U = N3.frac (-178013483102486537541441) (230666177247789651111250) := by simp only [q11EdgeS005G038082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (230666177247789651111250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (19429340882856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178013483102486537541441 : Int) * 184532941798231720889 * (19429340882856250000000 : Int) = (-178013483102486537541441 : Int) * 230666177247789651111250 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P03U / q11EdgeS005G038082Y) = N3.frac (-178013483102486537541441) (19429340882856250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P03AtanArgument = N3.frac (-178013483102486537541441) (19429340882856250000000) := by simp only [q11EdgeS005G038082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (19429340882856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19429340882856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-178013483102486537541441 : Int) * 19429340882856250000000 = (-178013483102486537541441 : Int) * 19429340882856250000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P03U / q11EdgeS005G038082Y) = q11EdgeS005G038082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P03LogK : Int := -1
def q11EdgeS005G038082P03LogDown : Rat := ((662644860579 : Rat) / 549755813888)
def q11EdgeS005G038082P03LogUp : Rat := ((1325289721159 : Rat) / 1099511627776)
def q11EdgeS005G038082P03LogY : Rat := ((112889046691 : Rat) / 1212400674467)
theorem q11EdgeS005G038082P03LogK_exact : logRed q11EdgeS005G038082P03LogArgument = q11EdgeS005G038082P03LogK := by
  have hBridge1 : q11EdgeS005G038082P03LogArgument = N3.frac (32066299453421489311412987039301695452792356481) (53206885326108712105391389580334998359876562500) := by simp only [q11EdgeS005G038082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (53206885326108712105391389580334998359876562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-23578277702533523661557426208212791585458735579 : Int) * 32066299453421489311412987039301695452792356481 + (14209967540316945915998107475864360386183756135 : Int) * 53206885326108712105391389580334998359876562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P03LogArgument.num = (32066299453421489311412987039301695452792356481 : Int) ∧ q11EdgeS005G038082P03LogArgument.den = (53206885326108712105391389580334998359876562500 : Nat) := N3.canonical hInt2 (-23578277702533523661557426208212791585458735579) (14209967540316945915998107475864360386183756135) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 32066299453421489311412987039301695452792356481 := by decide +kernel
  have hInt6 : (32066299453421489311412987039301695452792356481 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 32066299453421489311412987039301695452792356481 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 53206885326108712105391389580334998359876562500 := by decide +kernel
  have hInt9 : (53206885326108712105391389580334998359876562500 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 53206885326108712105391389580334998359876562500 = 155 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26603442663054356052695694790167499179938281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32066299453421489311412987039301695452792356481 : Int) * 2 * (26603442663054356052695694790167499179938281250 : Int) = (32066299453421489311412987039301695452792356481 : Int) * 53206885326108712105391389580334998359876562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P03LogArgument / pow2z (-1 : Int)) = N3.frac (32066299453421489311412987039301695452792356481) (26603442663054356052695694790167499179938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (26603442663054356052695694790167499179938281250 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (32066299453421489311412987039301695452792356481 : Int) * 3 ≤ (4 : Int) * 26603442663054356052695694790167499179938281250 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P03LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (26603442663054356052695694790167499179938281250 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 26603442663054356052695694790167499179938281250 ≤ (32066299453421489311412987039301695452792356481 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (154 : Int) - 155 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 32066299453421489311412987039301695452792356481 : Int) - (Nat.log2 53206885326108712105391389580334998359876562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G038082P03LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G038082P03LogDown_exact : rdn (q11EdgeS005G038082P03LogArgument / pow2z q11EdgeS005G038082P03LogK) = q11EdgeS005G038082P03LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G038082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G038082P03LogK]
  have hBridge9 : pow2z q11EdgeS005G038082P03LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G038082P03LogArgument = N3.frac (32066299453421489311412987039301695452792356481) (53206885326108712105391389580334998359876562500) := by simp only [q11EdgeS005G038082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26603442663054356052695694790167499179938281250 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (32066299453421489311412987039301695452792356481 : Int) * 2 * (26603442663054356052695694790167499179938281250 : Int) = (32066299453421489311412987039301695452792356481 : Int) * 53206885326108712105391389580334998359876562500 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P03LogArgument / pow2z q11EdgeS005G038082P03LogK) = N3.frac (32066299453421489311412987039301695452792356481) (26603442663054356052695694790167499179938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (26603442663054356052695694790167499179938281250 : Nat) := by decide +kernel
  have hInt18 : (1325289721158 : Int) * 26603442663054356052695694790167499179938281250 ≤ (32066299453421489311412987039301695452792356481 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (32066299453421489311412987039301695452792356481 : Int) * 1099511627776 < ((1325289721158 : Int)+1) * 26603442663054356052695694790167499179938281250 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G038082P03LogArgument / pow2z q11EdgeS005G038082P03LogK)) = N3.frac (1325289721158) 1099511627776 := root129_rdn_cert (1325289721158 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P03LogDown = N3.frac (662644860579) (549755813888) := by simp only [q11EdgeS005G038082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1325289721158 : Int) * 549755813888 = (662644860579 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G038082P03LogArgument / pow2z q11EdgeS005G038082P03LogK)) = q11EdgeS005G038082P03LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G038082P03LogUp_exact : rup (q11EdgeS005G038082P03LogArgument / pow2z q11EdgeS005G038082P03LogK) = q11EdgeS005G038082P03LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G038082P03LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G038082P03LogK]
  have hBridge16 : pow2z q11EdgeS005G038082P03LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G038082P03LogArgument = N3.frac (32066299453421489311412987039301695452792356481) (53206885326108712105391389580334998359876562500) := by simp only [q11EdgeS005G038082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26603442663054356052695694790167499179938281250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32066299453421489311412987039301695452792356481 : Int) * 2 * (26603442663054356052695694790167499179938281250 : Int) = (32066299453421489311412987039301695452792356481 : Int) * 53206885326108712105391389580334998359876562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P03LogArgument / pow2z q11EdgeS005G038082P03LogK) = N3.frac (32066299453421489311412987039301695452792356481) (26603442663054356052695694790167499179938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (26603442663054356052695694790167499179938281250 : Nat) := by decide +kernel
  have hInt25 : ((1325289721159 : Int)-1) * 26603442663054356052695694790167499179938281250 < (32066299453421489311412987039301695452792356481 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (32066299453421489311412987039301695452792356481 : Int) * 1099511627776 ≤ (1325289721159 : Int) * 26603442663054356052695694790167499179938281250 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G038082P03LogArgument / pow2z q11EdgeS005G038082P03LogK)) = N3.frac (1325289721159) 1099511627776 := root129_rup_cert (1325289721159 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G038082P03LogUp = N3.frac (1325289721159) (1099511627776) := by simp only [q11EdgeS005G038082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1325289721159 : Int) * 1099511627776 = (1325289721159 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G038082P03LogArgument / pow2z q11EdgeS005G038082P03LogK)) = q11EdgeS005G038082P03LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G038082P03LogY_exact : logCoordinate q11EdgeS005G038082P03LogDown = q11EdgeS005G038082P03LogY := by
  have hBridge1 : q11EdgeS005G038082P03LogDown = N3.frac (662644860579) (549755813888) := by simp only [q11EdgeS005G038082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((662644860579 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (112889046691 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P03LogDown - (1 : Rat)) = N3.frac (112889046691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((662644860579 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1212400674467 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P03LogDown + (1 : Rat)) = N3.frac (1212400674467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (112889046691 : Int) * 549755813888 * (1212400674467 : Int) = (112889046691 : Int) * 549755813888 * (1212400674467 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P03LogDown - (1 : Rat)) / (q11EdgeS005G038082P03LogDown + (1 : Rat))) = N3.frac (112889046691) (1212400674467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P03LogDown = ((q11EdgeS005G038082P03LogDown - (1 : Rat)) / (q11EdgeS005G038082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P03LogDown = N3.frac (112889046691) (1212400674467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (112889046691 : Int) * 1212400674467 = (112889046691 : Int) * 1212400674467 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P03LogDown = q11EdgeS005G038082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P03LogH0 : Rat := ((23846506319546950467398881651393817600263016022238987688884471272979086978840117577392194893926913355511943097487211180882252 : Rat) / 23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785)
def q11EdgeS005G038082P03LogH1 : Rat := ((5420241716679530639284637797127674548461781113054201533869163716282700618977353713920771773529287107 : Rat) / 16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065)
def q11EdgeS005G038082P03LogH2 : Rat := ((2214672861088524195932343563558605468487399528251346561358230894414739306592 : Rat) / 11004751869931695303091156467187255191490552492610339184920075776017773247585)
def q11EdgeS005G038082P03LogH3 : Rat := ((215357110599607041715539652280287051829629829853215 : Rat) / 1497331329954184175082663411952610599206106225325253)
def q11EdgeS005G038082P03LogH4 : Rat := ((16283764781693626565520308 : Rat) / 145521624149355614067674811)
def q11EdgeS005G038082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P03LogP1 : Rat := ((12743936862802778049481 : Rat) / 1469915395448036505734089)
def q11EdgeS005G038082P03LogP2 : Rat := ((162407926763103512598215204333972518884369361 : Rat) / 2160651269775157539801823105270722365376776659921)
def q11EdgeS005G038082P03LogP3 : Rat := ((2069716364687688714389213473722269454482610131685535655802338351641 : Rat) / 3175974565636852901325009081439323287587461036828380717148651017609746969)
def q11EdgeS005G038082P03LogP4 : Rat := ((26376334675489594191108976214827767341978054316544227709743046773899737452551162675548321 : Rat) / 4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241)
def q11EdgeS005G038082P03LogP5 : Rat := ((336138343776594989812742356166675507088644143896797414300059097999388078522542118813895820214144112384544471401 : Rat) / 6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449)
def q11EdgeS005G038082P03LogP6 : Rat := ((4283725830256021667491870551202819384902590362719707226647193186587277886881751996907881491485844127387916270433413350223996967392881 : Rat) / 10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961)
theorem q11EdgeS005G038082P03LogH6_exact : hsum (q11EdgeS005G038082P03LogY ^ 2) 6 0 = q11EdgeS005G038082P03LogH6 := by
  have hBridge1 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge8 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P03LogH5_exact : hsum (q11EdgeS005G038082P03LogY ^ 2) 5 1 = q11EdgeS005G038082P03LogH5 := by
  have hBridge1 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge8 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12743936862802778049481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1469915395448036505734089 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH6)) = q11EdgeS005G038082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 5 0 q11EdgeS005G038082P03LogH6 q11EdgeS005G038082P03LogH5 q11EdgeS005G038082P03LogH6_exact hBridge32
theorem q11EdgeS005G038082P03LogH4_exact : hsum (q11EdgeS005G038082P03LogY ^ 2) 4 2 = q11EdgeS005G038082P03LogH4 := by
  have hBridge1 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge8 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P03LogH4 = N3.frac (16283764781693626565520308) (145521624149355614067674811) := by simp only [q11EdgeS005G038082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16169069349928401563074979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12743936862802778049481 : Int) * (1 : Int) * (16169069349928401563074979 : Int) = (12743936862802778049481 : Int) * 1469915395448036505734089 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH5) = N3.frac (12743936862802778049481) (16169069349928401563074979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16169069349928401563074979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (145521624149355614067674811 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16169069349928401563074979 + (12743936862802778049481 : Int) * 9) * (145521624149355614067674811 : Int) = (16283764781693626565520308 : Int) * 9 * 16169069349928401563074979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH5)) = N3.frac (16283764781693626565520308) (145521624149355614067674811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145521624149355614067674811 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (145521624149355614067674811 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16283764781693626565520308 : Int) * 145521624149355614067674811 = (16283764781693626565520308 : Int) * 145521624149355614067674811 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH5)) = q11EdgeS005G038082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 4 1 q11EdgeS005G038082P03LogH5 q11EdgeS005G038082P03LogH4 q11EdgeS005G038082P03LogH5_exact hBridge32
theorem q11EdgeS005G038082P03LogH3_exact : hsum (q11EdgeS005G038082P03LogY ^ 2) 3 3 = q11EdgeS005G038082P03LogH3 := by
  have hBridge1 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge8 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P03LogH3 = N3.frac (215357110599607041715539652280287051829629829853215) (1497331329954184175082663411952610599206106225325253) := by simp only [q11EdgeS005G038082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P03LogH4 = N3.frac (16283764781693626565520308) (145521624149355614067674811) := by simp only [q11EdgeS005G038082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (145521624149355614067674811 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (213904475707740596440380487421801514172300889332179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12743936862802778049481 : Int) * (16283764781693626565520308 : Int) * (213904475707740596440380487421801514172300889332179 : Int) = (207519270266635039308452122640791093904134360148 : Int) * 1469915395448036505734089 * 145521624149355614067674811 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH4) = N3.frac (207519270266635039308452122640791093904134360148) (213904475707740596440380487421801514172300889332179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (213904475707740596440380487421801514172300889332179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1497331329954184175082663411952610599206106225325253 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 213904475707740596440380487421801514172300889332179 + (207519270266635039308452122640791093904134360148 : Int) * 7) * (1497331329954184175082663411952610599206106225325253 : Int) = (215357110599607041715539652280287051829629829853215 : Int) * 7 * 213904475707740596440380487421801514172300889332179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH4)) = N3.frac (215357110599607041715539652280287051829629829853215) (1497331329954184175082663411952610599206106225325253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1497331329954184175082663411952610599206106225325253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1497331329954184175082663411952610599206106225325253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (215357110599607041715539652280287051829629829853215 : Int) * 1497331329954184175082663411952610599206106225325253 = (215357110599607041715539652280287051829629829853215 : Int) * 1497331329954184175082663411952610599206106225325253 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH4)) = q11EdgeS005G038082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 3 2 q11EdgeS005G038082P03LogH4 q11EdgeS005G038082P03LogH3 q11EdgeS005G038082P03LogH4_exact hBridge32
theorem q11EdgeS005G038082P03LogH2_exact : hsum (q11EdgeS005G038082P03LogY ^ 2) 2 4 = q11EdgeS005G038082P03LogH2 := by
  have hBridge1 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge8 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P03LogH2 = N3.frac (2214672861088524195932343563558605468487399528251346561358230894414739306592) (11004751869931695303091156467187255191490552492610339184920075776017773247585) := by simp only [q11EdgeS005G038082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P03LogH3 = N3.frac (215357110599607041715539652280287051829629829853215) (1497331329954184175082663411952610599206106225325253) := by simp only [q11EdgeS005G038082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1497331329954184175082663411952610599206106225325253 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2200950373986339060618231293437451038298110498522067836984015155203554649517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12743936862802778049481 : Int) * (215357110599607041715539652280287051829629829853215 : Int) * (2200950373986339060618231293437451038298110498522067836984015155203554649517 : Int) = (2744497420437027062822454024230886037857805945855744874843147842236931415 : Int) * 1469915395448036505734089 * 1497331329954184175082663411952610599206106225325253 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH3) = N3.frac (2744497420437027062822454024230886037857805945855744874843147842236931415) (2200950373986339060618231293437451038298110498522067836984015155203554649517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2200950373986339060618231293437451038298110498522067836984015155203554649517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11004751869931695303091156467187255191490552492610339184920075776017773247585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2200950373986339060618231293437451038298110498522067836984015155203554649517 + (2744497420437027062822454024230886037857805945855744874843147842236931415 : Int) * 5) * (11004751869931695303091156467187255191490552492610339184920075776017773247585 : Int) = (2214672861088524195932343563558605468487399528251346561358230894414739306592 : Int) * 5 * 2200950373986339060618231293437451038298110498522067836984015155203554649517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH3)) = N3.frac (2214672861088524195932343563558605468487399528251346561358230894414739306592) (11004751869931695303091156467187255191490552492610339184920075776017773247585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11004751869931695303091156467187255191490552492610339184920075776017773247585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11004751869931695303091156467187255191490552492610339184920075776017773247585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2214672861088524195932343563558605468487399528251346561358230894414739306592 : Int) * 11004751869931695303091156467187255191490552492610339184920075776017773247585 = (2214672861088524195932343563558605468487399528251346561358230894414739306592 : Int) * 11004751869931695303091156467187255191490552492610339184920075776017773247585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH3)) = q11EdgeS005G038082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 2 3 q11EdgeS005G038082P03LogH3 q11EdgeS005G038082P03LogH2 q11EdgeS005G038082P03LogH3_exact hBridge32
theorem q11EdgeS005G038082P03LogH1_exact : hsum (q11EdgeS005G038082P03LogY ^ 2) 1 5 = q11EdgeS005G038082P03LogH1 := by
  have hBridge1 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge8 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P03LogH1 = N3.frac (5420241716679530639284637797127674548461781113054201533869163716282700618977353713920771773529287107) (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065) := by simp only [q11EdgeS005G038082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P03LogH2 = N3.frac (2214672861088524195932343563558605468487399528251346561358230894414739306592) (11004751869931695303091156467187255191490552492610339184920075776017773247585) := by simp only [q11EdgeS005G038082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11004751869931695303091156467187255191490552492610339184920075776017773247585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12743936862802778049481 : Int) * (2214672861088524195932343563558605468487399528251346561358230894414739306592 : Int) * (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 : Int) = (28223651113474939705384254714166392767366092279828480649145679029678143248921206871907028205478752 : Int) * 1469915395448036505734089 * 11004751869931695303091156467187255191490552492610339184920075776017773247585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH2) = N3.frac (28223651113474939705384254714166392767366092279828480649145679029678143248921206871907028205478752) (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 + (28223651113474939705384254714166392767366092279828480649145679029678143248921206871907028205478752 : Int) * 3) * (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 : Int) = (5420241716679530639284637797127674548461781113054201533869163716282700618977353713920771773529287107 : Int) * 3 * 16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH2)) = N3.frac (5420241716679530639284637797127674548461781113054201533869163716282700618977353713920771773529287107) (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5420241716679530639284637797127674548461781113054201533869163716282700618977353713920771773529287107 : Int) * 16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 = (5420241716679530639284637797127674548461781113054201533869163716282700618977353713920771773529287107 : Int) * 16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH2)) = q11EdgeS005G038082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 1 4 q11EdgeS005G038082P03LogH2 q11EdgeS005G038082P03LogH1 q11EdgeS005G038082P03LogH2_exact hBridge32
theorem q11EdgeS005G038082P03LogH0_exact : hsum (q11EdgeS005G038082P03LogY ^ 2) 0 6 = q11EdgeS005G038082P03LogH0 := by
  have hBridge1 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge8 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P03LogH0 = N3.frac (23846506319546950467398881651393817600263016022238987688884471272979086978840117577392194893926913355511943097487211180882252) (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785) := by simp only [q11EdgeS005G038082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P03LogH1 = N3.frac (5420241716679530639284637797127674548461781113054201533869163716282700618977353713920771773529287107) (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065) := by simp only [q11EdgeS005G038082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (12743936862802778049481 : Int) * (5420241716679530639284637797127674548461781113054201533869163716282700618977353713920771773529287107 : Int) * (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 : Int) = (69075218218493681827869461563697347922427020883166344382264994023039383638305798420933237339541326240802640405185901341467 : Int) * 1469915395448036505734089 * 16176054196698167098737760627240524467083245062323119159660054111759067427185297521146594235971425065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH1) = N3.frac (69075218218493681827869461563697347922427020883166344382264994023039383638305798420933237339541326240802640405185901341467) (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 + (69075218218493681827869461563697347922427020883166344382264994023039383638305798420933237339541326240802640405185901341467 : Int) * 1) * (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 : Int) = (23846506319546950467398881651393817600263016022238987688884471272979086978840117577392194893926913355511943097487211180882252 : Int) * 1 * 23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH1)) = N3.frac (23846506319546950467398881651393817600263016022238987688884471272979086978840117577392194893926913355511943097487211180882252) (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23846506319546950467398881651393817600263016022238987688884471272979086978840117577392194893926913355511943097487211180882252 : Int) * 23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 = (23846506319546950467398881651393817600263016022238987688884471272979086978840117577392194893926913355511943097487211180882252 : Int) * 23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P03LogY ^ 2) * q11EdgeS005G038082P03LogH1)) = q11EdgeS005G038082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 0 5 q11EdgeS005G038082P03LogH1 q11EdgeS005G038082P03LogH0 q11EdgeS005G038082P03LogH1_exact hBridge32
theorem q11EdgeS005G038082P03LogP0_exact : (q11EdgeS005G038082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P03LogP0 := by
  have hBridge1 : q11EdgeS005G038082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P03LogP1_exact : (q11EdgeS005G038082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P03LogP1 := by
  have hBridge1 : q11EdgeS005G038082P03LogP1 = N3.frac (12743936862802778049481) (1469915395448036505734089) := by simp only [q11EdgeS005G038082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge10 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (12743936862802778049481 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1 * 1469915395448036505734089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P03LogP0 * (q11EdgeS005G038082P03LogY ^ 2)) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12743936862802778049481 : Int) * 1469915395448036505734089 = (12743936862802778049481 : Int) * 1469915395448036505734089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P03LogP0 * (q11EdgeS005G038082P03LogY ^ 2)) = q11EdgeS005G038082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 0 q11EdgeS005G038082P03LogP0 q11EdgeS005G038082P03LogP1 q11EdgeS005G038082P03LogP0_exact hBridge19
theorem q11EdgeS005G038082P03LogP2_exact : (q11EdgeS005G038082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P03LogP2 := by
  have hBridge1 : q11EdgeS005G038082P03LogP2 = N3.frac (162407926763103512598215204333972518884369361) (2160651269775157539801823105270722365376776659921) := by simp only [q11EdgeS005G038082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P03LogP1 = N3.frac (12743936862802778049481) (1469915395448036505734089) := by simp only [q11EdgeS005G038082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge10 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge9.trans hBridge8
  have hInt11 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2160651269775157539801823105270722365376776659921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12743936862802778049481 : Int) * (12743936862802778049481 : Int) * (2160651269775157539801823105270722365376776659921 : Int) = (162407926763103512598215204333972518884369361 : Int) * 1469915395448036505734089 * 1469915395448036505734089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P03LogP1 * (q11EdgeS005G038082P03LogY ^ 2)) = N3.frac (162407926763103512598215204333972518884369361) (2160651269775157539801823105270722365376776659921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2160651269775157539801823105270722365376776659921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2160651269775157539801823105270722365376776659921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (162407926763103512598215204333972518884369361 : Int) * 2160651269775157539801823105270722365376776659921 = (162407926763103512598215204333972518884369361 : Int) * 2160651269775157539801823105270722365376776659921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P03LogP1 * (q11EdgeS005G038082P03LogY ^ 2)) = q11EdgeS005G038082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 1 q11EdgeS005G038082P03LogP1 q11EdgeS005G038082P03LogP2 q11EdgeS005G038082P03LogP1_exact hBridge19
theorem q11EdgeS005G038082P03LogP3_exact : (q11EdgeS005G038082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P03LogP3 := by
  have hBridge1 : q11EdgeS005G038082P03LogP3 = N3.frac (2069716364687688714389213473722269454482610131685535655802338351641) (3175974565636852901325009081439323287587461036828380717148651017609746969) := by simp only [q11EdgeS005G038082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P03LogP2 = N3.frac (162407926763103512598215204333972518884369361) (2160651269775157539801823105270722365376776659921) := by simp only [q11EdgeS005G038082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge10 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge9.trans hBridge8
  have hInt11 : (2160651269775157539801823105270722365376776659921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3175974565636852901325009081439323287587461036828380717148651017609746969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (162407926763103512598215204333972518884369361 : Int) * (12743936862802778049481 : Int) * (3175974565636852901325009081439323287587461036828380717148651017609746969 : Int) = (2069716364687688714389213473722269454482610131685535655802338351641 : Int) * 2160651269775157539801823105270722365376776659921 * 1469915395448036505734089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P03LogP2 * (q11EdgeS005G038082P03LogY ^ 2)) = N3.frac (2069716364687688714389213473722269454482610131685535655802338351641) (3175974565636852901325009081439323287587461036828380717148651017609746969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3175974565636852901325009081439323287587461036828380717148651017609746969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3175974565636852901325009081439323287587461036828380717148651017609746969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2069716364687688714389213473722269454482610131685535655802338351641 : Int) * 3175974565636852901325009081439323287587461036828380717148651017609746969 = (2069716364687688714389213473722269454482610131685535655802338351641 : Int) * 3175974565636852901325009081439323287587461036828380717148651017609746969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P03LogP2 * (q11EdgeS005G038082P03LogY ^ 2)) = q11EdgeS005G038082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 2 q11EdgeS005G038082P03LogP2 q11EdgeS005G038082P03LogP3 q11EdgeS005G038082P03LogP2_exact hBridge19
theorem q11EdgeS005G038082P03LogP4_exact : (q11EdgeS005G038082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P03LogP4 := by
  have hBridge1 : q11EdgeS005G038082P03LogP4 = N3.frac (26376334675489594191108976214827767341978054316544227709743046773899737452551162675548321) (4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241) := by simp only [q11EdgeS005G038082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P03LogP3 = N3.frac (2069716364687688714389213473722269454482610131685535655802338351641) (3175974565636852901325009081439323287587461036828380717148651017609746969) := by simp only [q11EdgeS005G038082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge10 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge9.trans hBridge8
  have hInt11 : (3175974565636852901325009081439323287587461036828380717148651017609746969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2069716364687688714389213473722269454482610131685535655802338351641 : Int) * (12743936862802778049481 : Int) * (4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241 : Int) = (26376334675489594191108976214827767341978054316544227709743046773899737452551162675548321 : Int) * 3175974565636852901325009081439323287587461036828380717148651017609746969 * 1469915395448036505734089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P03LogP3 * (q11EdgeS005G038082P03LogY ^ 2)) = N3.frac (26376334675489594191108976214827767341978054316544227709743046773899737452551162675548321) (4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26376334675489594191108976214827767341978054316544227709743046773899737452551162675548321 : Int) * 4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241 = (26376334675489594191108976214827767341978054316544227709743046773899737452551162675548321 : Int) * 4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P03LogP3 * (q11EdgeS005G038082P03LogY ^ 2)) = q11EdgeS005G038082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 3 q11EdgeS005G038082P03LogP3 q11EdgeS005G038082P03LogP4 q11EdgeS005G038082P03LogP3_exact hBridge19
theorem q11EdgeS005G038082P03LogP5_exact : (q11EdgeS005G038082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P03LogP5 := by
  have hBridge1 : q11EdgeS005G038082P03LogP5 = N3.frac (336138343776594989812742356166675507088644143896797414300059097999388078522542118813895820214144112384544471401) (6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449) := by simp only [q11EdgeS005G038082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P03LogP4 = N3.frac (26376334675489594191108976214827767341978054316544227709743046773899737452551162675548321) (4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241) := by simp only [q11EdgeS005G038082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge10 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge9.trans hBridge8
  have hInt11 : (4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26376334675489594191108976214827767341978054316544227709743046773899737452551162675548321 : Int) * (12743936862802778049481 : Int) * (6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449 : Int) = (336138343776594989812742356166675507088644143896797414300059097999388078522542118813895820214144112384544471401 : Int) * 4668413909581000605696323413345028706228930753917206106683998300651967511453188317791224887726241 * 1469915395448036505734089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P03LogP4 * (q11EdgeS005G038082P03LogY ^ 2)) = N3.frac (336138343776594989812742356166675507088644143896797414300059097999388078522542118813895820214144112384544471401) (6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (336138343776594989812742356166675507088644143896797414300059097999388078522542118813895820214144112384544471401 : Int) * 6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449 = (336138343776594989812742356166675507088644143896797414300059097999388078522542118813895820214144112384544471401 : Int) * 6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P03LogP4 * (q11EdgeS005G038082P03LogY ^ 2)) = q11EdgeS005G038082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 4 q11EdgeS005G038082P03LogP4 q11EdgeS005G038082P03LogP5 q11EdgeS005G038082P03LogP4_exact hBridge19
theorem q11EdgeS005G038082P03LogP6_exact : (q11EdgeS005G038082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P03LogP6 := by
  have hBridge1 : q11EdgeS005G038082P03LogP6 = N3.frac (4283725830256021667491870551202819384902590362719707226647193186587277886881751996907881491485844127387916270433413350223996967392881) (10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961) := by simp only [q11EdgeS005G038082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P03LogP5 = N3.frac (336138343776594989812742356166675507088644143896797414300059097999388078522542118813895820214144112384544471401) (6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449) := by simp only [q11EdgeS005G038082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge10 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge9.trans hBridge8
  have hInt11 : (6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (336138343776594989812742356166675507088644143896797414300059097999388078522542118813895820214144112384544471401 : Int) * (12743936862802778049481 : Int) * (10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961 : Int) = (4283725830256021667491870551202819384902590362719707226647193186587277886881751996907881491485844127387916270433413350223996967392881 : Int) * 6862173478016870645186439304424277129102623088414378454401791133897849233824476703887810001901117468765119901033773529449 * 1469915395448036505734089 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P03LogP5 * (q11EdgeS005G038082P03LogY ^ 2)) = N3.frac (4283725830256021667491870551202819384902590362719707226647193186587277886881751996907881491485844127387916270433413350223996967392881) (10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4283725830256021667491870551202819384902590362719707226647193186587277886881751996907881491485844127387916270433413350223996967392881 : Int) * 10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961 = (4283725830256021667491870551202819384902590362719707226647193186587277886881751996907881491485844127387916270433413350223996967392881 : Int) * 10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P03LogP5 * (q11EdgeS005G038082P03LogY ^ 2)) = q11EdgeS005G038082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03LogY ^ 2) 5 q11EdgeS005G038082P03LogP5 q11EdgeS005G038082P03LogP6 q11EdgeS005G038082P03LogP5_exact hBridge19
def q11EdgeS005G038082P03LogPositive : QI := ⟨((-556773110419 : Rat) / 1099511627776), ((-556773110417 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P03LogPositive_exact : logPos q11EdgeS005G038082P03LogArgument q11EdgeS005G038082P03LogK = q11EdgeS005G038082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P03LogArgument q11EdgeS005G038082P03LogK q11EdgeS005G038082P03LogDown q11EdgeS005G038082P03LogUp q11EdgeS005G038082P03LogY q11EdgeS005G038082P03LogH0 q11EdgeS005G038082P03LogP6 q11EdgeS005G038082P03LogPositive
    q11EdgeS005G038082P03LogDown_exact q11EdgeS005G038082P03LogUp_exact q11EdgeS005G038082P03LogY_exact q11EdgeS005G038082P03LogH0_exact q11EdgeS005G038082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P03LogDown = N3.frac (662644860579) (549755813888) := by simp only [q11EdgeS005G038082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P03LogUp = N3.frac (1325289721159) (1099511627776) := by simp only [q11EdgeS005G038082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P03LogY = N3.frac (112889046691) (1212400674467) := by simp only [q11EdgeS005G038082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P03LogH0 = N3.frac (23846506319546950467398881651393817600263016022238987688884471272979086978840117577392194893926913355511943097487211180882252) (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785) := by simp only [q11EdgeS005G038082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P03LogP6 = N3.frac (4283725830256021667491870551202819384902590362719707226647193186587277886881751996907881491485844127387916270433413350223996967392881) (10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961) := by simp only [q11EdgeS005G038082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (662644860579 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1212400674467 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1212400674467 ≤ (112889046691 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G038082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (112889046691 : Int) * (23846506319546950467398881651393817600263016022238987688884471272979086978840117577392194893926913355511943097487211180882252 : Int) * (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 : Int) = (2692009365324562257280856624065379860304829189615018175571053259240184356620832162218157295399487114131899226540368947773993792601228132 : Int) * 1212400674467 * 23777431101328456785571012189830120252340589001355821344502206278956047595201811778971261656587372029271140457082025279540785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0) = N3.frac (2692009365324562257280856624065379860304829189615018175571053259240184356620832162218157295399487114131899226540368947773993792601228132) (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2692009365324562257280856624065379860304829189615018175571053259240184356620832162218157295399487114131899226540368947773993792601228132 : Int) * (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 : Int) = (5384018730649124514561713248130759720609658379230036351142106518480368713241664324436314590798974228263798453080737895547987585202456264 : Int) * 1 * 28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) = N3.frac (5384018730649124514561713248130759720609658379230036351142106518480368713241664324436314590798974228263798453080737895547987585202456264) (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12229260632185606949450712426902075259100060788351065605636338750561462788486088743129679387227140178082248314424464544943388577263631569701442785275000524787 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (112889046691 : Int) * (4283725830256021667491870551202819384902590362719707226647193186587277886881751996907881491485844127387916270433413350223996967392881 : Int) * (12229260632185606949450712426902075259100060788351065605636338750561462788486088743129679387227140178082248314424464544943388577263631569701442785275000524787 : Int) = (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771 : Int) * 1212400674467 * 10086814441572196457914948900016690458217500417162827237772797898099457976772488884295132846702222419477399964335980533774006849480826312204686961 := by decide +kernel
  have hBridge31 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) = N3.frac (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771) (12229260632185606949450712426902075259100060788351065605636338750561462788486088743129679387227140178082248314424464544943388577263631569701442785275000524787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1212400674467 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (112889046691 : Int) * (112889046691 : Int) * (1469915395448036505734089 : Int) = (12743936862802778049481 : Int) * 1212400674467 * 1212400674467 := by decide +kernel
  have hBridge36 : (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) = N3.frac (12743936862802778049481) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G038082P03LogY ^ 2) = (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogY) := pow_two q11EdgeS005G038082P03LogY
  have hBridge38 : (q11EdgeS005G038082P03LogY ^ 2) = N3.frac (12743936862802778049481) (1469915395448036505734089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1469915395448036505734089 - (12743936862802778049481 : Int) * 1) * (1469915395448036505734089 : Int) = (1457171458585233727684608 : Int) * 1 * 1469915395448036505734089 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2)) = N3.frac (1457171458585233727684608) (1469915395448036505734089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (12229260632185606949450712426902075259100060788351065605636338750561462788486088743129679387227140178082248314424464544943388577263631569701442785275000524787 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1469915395448036505734089 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (12123234852839422509815089025929387557118773616278020872863097331219196169849378343669569069724429741783569322163304193577528106622773916503430410768182411264 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1457171458585233727684608 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771 : Int) * 1469915395448036505734089 * (12123234852839422509815089025929387557118773616278020872863097331219196169849378343669569069724429741783569322163304193577528106622773916503430410768182411264 : Int) = (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771 : Int) * 12229260632185606949450712426902075259100060788351065605636338750561462788486088743129679387227140178082248314424464544943388577263631569701442785275000524787 * (1457171458585233727684608 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))) = N3.frac (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771) (12123234852839422509815089025929387557118773616278020872863097331219196169849378343669569069724429741783569322163304193577528106622773916503430410768182411264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (12123234852839422509815089025929387557118773616278020872863097331219196169849378343669569069724429741783569322163304193577528106622773916503430410768182411264 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771 : Int) * (6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632 : Int) = (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771 : Int) * 1 * 12123234852839422509815089025929387557118773616278020872863097331219196169849378343669569069724429741783569322163304193577528106622773916503430410768182411264 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2)))) = N3.frac (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771) (6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G038082P03LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G038082P03LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G038082P03LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G038082P03LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1325289721159 : Int) * 549755813888 - (662644860579 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G038082P03LogUp - q11EdgeS005G038082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1325289721158 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (662644860579 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1325289721158 : Int) = (1 : Int) * 1099511627776 * (662644860579 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G038082P03LogUp - q11EdgeS005G038082P03LogDown) / q11EdgeS005G038082P03LogDown) = N3.frac (1) (1325289721158) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (777907569723862944379801545830469034915121307044506339342048745419898420898668443718797348640650908431112364838812019087891386841627992975636784690958371389440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5384018730649124514561713248130759720609658379230036351142106518480368713241664324436314590798974228263798453080737895547987585202456264 : Int) * 6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632 - (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771 : Int) * 28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595) * (777907569723862944379801545830469034915121307044506339342048745419898420898668443718797348640650908431112364838812019087891386841627992975636784690958371389440 : Int) = (145285896792349114035053674268393806736358089312542818186843010754990579906601744854367075968892075480339049089463143442040289593315206101694366115659102945583 : Int) * 28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 * 6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) = N3.frac (145285896792349114035053674268393806736358089312542818186843010754990579906601744854367075968892075480339049089463143442040289593315206101694366115659102945583) (777907569723862944379801545830469034915121307044506339342048745419898420898668443718797348640650908431112364838812019087891386841627992975636784690958371389440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G038082P03LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (777907569723862944379801545830469034915121307044506339342048745419898420898668443718797348640650908431112364838812019087891386841627992975636784690958371389440 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (74187046978365225255947260458990958682548647598696359571652292768468706216685146686439261306824770777808414920693590077199114498293685243190458745094144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((145285896792349114035053674268393806736358089312542818186843010754990579906601744854367075968892075480339049089463143442040289593315206101694366115659102945583 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 777907569723862944379801545830469034915121307044506339342048745419898420898668443718797348640650908431112364838812019087891386841627992975636784690958371389440) * (74187046978365225255947260458990958682548647598696359571652292768468706216685146686439261306824770777808414920693590077199114498293685243190458745094144000000000000000000000 : Int) = (-37566999616430812778085275782833963735757491641129143816019231589822379848284443310598422868267673018508148715598350544589242655368328912796077746080315935112128119832738817 : Int) * 777907569723862944379801545830469034915121307044506339342048745419898420898668443718797348640650908431112364838812019087891386841627992975636784690958371389440 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) + ((q11EdgeS005G038082P03LogK : Rat) * L2.hi)) = N3.frac (-37566999616430812778085275782833963735757491641129143816019231589822379848284443310598422868267673018508148715598350544589242655368328912796077746080315935112128119832738817) (74187046978365225255947260458990958682548647598696359571652292768468706216685146686439261306824770777808414920693590077199114498293685243190458745094144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2333722709171588833139404637491407104745363921133519018026146236259695262696005331156392045921952725293337094516436057263674160524883978926910354072875114168320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5384018730649124514561713248130759720609658379230036351142106518480368713241664324436314590798974228263798453080737895547987585202456264 : Int) * 6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632 + (483585725263214770505397451517662983753108423943911654854825111024748288318785917574816321318240176662242631722156182499939528960657347750006771 : Int) * 28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595) * (2333722709171588833139404637491407104745363921133519018026146236259695262696005331156392045921952725293337094516436057263674160524883978926910354072875114168320 : Int) = (435857690377419703113613698178470576246742868435118348046965844239209955055294290745106693063208835008432192204419357152546929040470571742382804504744814050419 : Int) * 28827773504343243626526557972673916432089446340643839775531229654975874453071229993805142759856465581803381156584538115657591950034636595 * 6061617426419711254907544512964693778559386808139010436431548665609598084924689171834784534862214870891784661081652096788764053311386958251715205384091205632 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) = N3.frac (435857690377419703113613698178470576246742868435118348046965844239209955055294290745106693063208835008432192204419357152546929040470571742382804504744814050419) (2333722709171588833139404637491407104745363921133519018026146236259695262696005331156392045921952725293337094516436057263674160524883978926910354072875114168320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2333722709171588833139404637491407104745363921133519018026146236259695262696005331156392045921952725293337094516436057263674160524883978926910354072875114168320 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1325289721158 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (259302523241287648126600515276823011638373769014835446447349581806632806966222814572932449546883636143704121612937339695963795613875997658545594896986123796480 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((435857690377419703113613698178470576246742868435118348046965844239209955055294290745106693063208835008432192204419357152546929040470571742382804504744814050419 : Int) * 1325289721158 + (1 : Int) * 2333722709171588833139404637491407104745363921133519018026146236259695262696005331156392045921952725293337094516436057263674160524883978926910354072875114168320) * (259302523241287648126600515276823011638373769014835446447349581806632806966222814572932449546883636143704121612937339695963795613875997658545594896986123796480 : Int) = (48428632264353402026024474387766051392659263951948357568840846365217533751656559506110036030560013562122403106293303600289515764028210407657564558194788401051 : Int) * 2333722709171588833139404637491407104745363921133519018026146236259695262696005331156392045921952725293337094516436057263674160524883978926910354072875114168320 * 1325289721158 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) + ((q11EdgeS005G038082P03LogUp - q11EdgeS005G038082P03LogDown) / q11EdgeS005G038082P03LogDown)) = N3.frac (48428632264353402026024474387766051392659263951948357568840846365217533751656559506110036030560013562122403106293303600289515764028210407657564558194788401051) (259302523241287648126600515276823011638373769014835446447349581806632806966222814572932449546883636143704121612937339695963795613875997658545594896986123796480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G038082P03LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (259302523241287648126600515276823011638373769014835446447349581806632806966222814572932449546883636143704121612937339695963795613875997658545594896986123796480 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (24729015659455075085315753486330319560849549199565453190550764256156235405561715562146420435608256925936138306897863359066371499431228414396819581698048000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((48428632264353402026024474387766051392659263951948357568840846365217533751656559506110036030560013562122403106293303600289515764028210407657564558194788401051 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 259302523241287648126600515276823011638373769014835446447349581806632806966222814572932449546883636143704121612937339695963795613875997658545594896986123796480) * (24729015659455075085315753486330319560849549199565453190550764256156235405561715562146420435608256925936138306897863359066371499431228414396819581698048000000000000000000000 : Int) = (-12522333205454332585402736820474651756154917763447876215161233526471118610071725905073725002017968539581459296481295965168403848086890266427179375997296758308910108220621141 : Int) * 259302523241287648126600515276823011638373769014835446447349581806632806966222814572932449546883636143704121612937339695963795613875997658545594896986123796480 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) + ((q11EdgeS005G038082P03LogUp - q11EdgeS005G038082P03LogDown) / q11EdgeS005G038082P03LogDown)) + ((q11EdgeS005G038082P03LogK : Rat) * L2.lo)) = N3.frac (-12522333205454332585402736820474651756154917763447876215161233526471118610071725905073725002017968539581459296481295965168403848086890266427179375997296758308910108220621141) (24729015659455075085315753486330319560849549199565453190550764256156235405561715562146420435608256925936138306897863359066371499431228414396819581698048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (74187046978365225255947260458990958682548647598696359571652292768468706216685146686439261306824770777808414920693590077199114498293685243190458745094144000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-556773110419 : Int) * 74187046978365225255947260458990958682548647598696359571652292768468706216685146686439261306824770777808414920693590077199114498293685243190458745094144000000000000000000000 ≤ (-37566999616430812778085275782833963735757491641129143816019231589822379848284443310598422868267673018508148715598350544589242655368328912796077746080315935112128119832738817 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-37566999616430812778085275782833963735757491641129143816019231589822379848284443310598422868267673018508148715598350544589242655368328912796077746080315935112128119832738817 : Int) * 1099511627776 < ((-556773110419 : Int)+1) * 74187046978365225255947260458990958682548647598696359571652292768468706216685146686439261306824770777808414920693590077199114498293685243190458745094144000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) + ((q11EdgeS005G038082P03LogK : Rat) * L2.hi))) = N3.frac (-556773110419) 1099511627776 := root129_rdn_cert (-556773110419 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24729015659455075085315753486330319560849549199565453190550764256156235405561715562146420435608256925936138306897863359066371499431228414396819581698048000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-556773110417 : Int)-1) * 24729015659455075085315753486330319560849549199565453190550764256156235405561715562146420435608256925936138306897863359066371499431228414396819581698048000000000000000000000 < (-12522333205454332585402736820474651756154917763447876215161233526471118610071725905073725002017968539581459296481295965168403848086890266427179375997296758308910108220621141 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-12522333205454332585402736820474651756154917763447876215161233526471118610071725905073725002017968539581459296481295965168403848086890266427179375997296758308910108220621141 : Int) * 1099511627776 ≤ (-556773110417 : Int) * 24729015659455075085315753486330319560849549199565453190550764256156235405561715562146420435608256925936138306897863359066371499431228414396819581698048000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) + ((q11EdgeS005G038082P03LogUp - q11EdgeS005G038082P03LogDown) / q11EdgeS005G038082P03LogDown)) + ((q11EdgeS005G038082P03LogK : Rat) * L2.lo))) = N3.frac (-556773110417) 1099511627776 := root129_rup_cert (-556773110417 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G038082P03LogPositive.lo = N3.frac (-556773110419) (1099511627776) := by simp only [q11EdgeS005G038082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G038082P03LogPositive.hi = N3.frac (-556773110417) (1099511627776) := by simp only [q11EdgeS005G038082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-556773110419 : Int) * 1099511627776 = (-556773110419 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) + ((q11EdgeS005G038082P03LogK : Rat) * L2.hi))) = q11EdgeS005G038082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-556773110417 : Int) * 1099511627776 = (-556773110417 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P03LogY * q11EdgeS005G038082P03LogP6) / ((1 : Rat) - (q11EdgeS005G038082P03LogY ^ 2))))) + ((q11EdgeS005G038082P03LogUp - q11EdgeS005G038082P03LogDown) / q11EdgeS005G038082P03LogDown)) + ((q11EdgeS005G038082P03LogK : Rat) * L2.lo))) = q11EdgeS005G038082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G038082P03LogValue : QI := ⟨((-556773110419 : Rat) / 1099511627776), ((-556773110417 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P03LogValue_exact : logI q11EdgeS005G038082P03LogArgument = q11EdgeS005G038082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P03LogArgument q11EdgeS005G038082P03LogK q11EdgeS005G038082P03LogPositive q11EdgeS005G038082P03LogValue q11EdgeS005G038082P03LogK_exact q11EdgeS005G038082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P03LogArgument = N3.frac (32066299453421489311412987039301695452792356481) (53206885326108712105391389580334998359876562500) := by simp only [q11EdgeS005G038082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (53206885326108712105391389580334998359876562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 53206885326108712105391389580334998359876562500 < (32066299453421489311412987039301695452792356481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P03LogPositive.lo = N3.frac (-556773110419) (1099511627776) := by simp only [q11EdgeS005G038082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P03LogPositive.hi = N3.frac (-556773110417) (1099511627776) := by simp only [q11EdgeS005G038082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P03LogValue.lo = N3.frac (-556773110419) (1099511627776) := by simp only [q11EdgeS005G038082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P03LogValue.hi = N3.frac (-556773110417) (1099511627776) := by simp only [q11EdgeS005G038082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-556773110419 : Int) * 1099511627776 = (-556773110419 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P03LogPositive.lo = q11EdgeS005G038082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-556773110417 : Int) * 1099511627776 = (-556773110417 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P03LogPositive.hi = q11EdgeS005G038082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P03AtanMagnitude : Rat := ((178013483102486537541441 : Rat) / 19429340882856250000000)
def q11EdgeS005G038082P03AtanReduced : Rat := ((19429340882856250000000 : Rat) / 178013483102486537541441)
def q11EdgeS005G038082P03AtanRatio : Rat := ((19429340882856250000000 : Rat) / 178013483102486537541441)
def q11EdgeS005G038082P03AtanDown : Rat := ((15000820337 : Rat) / 137438953472)
def q11EdgeS005G038082P03AtanUp : Rat := ((120006562697 : Rat) / 1099511627776)
def q11EdgeS005G038082P03AtanIndex : Nat := 0
theorem q11EdgeS005G038082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P03AtanArgument = q11EdgeS005G038082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P03AtanArgument = N3.frac (-178013483102486537541441) (19429340882856250000000) := by simp only [q11EdgeS005G038082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (19429340882856250000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-178013483102486537541441 : Int) * 1 < (0 : Int) * 19429340882856250000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P03AtanArgument) = N3.frac (178013483102486537541441) (19429340882856250000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-178013483102486537541441) (19429340882856250000000))
  have hBridge8 : q11EdgeS005G038082P03AtanMagnitude = N3.frac (178013483102486537541441) (19429340882856250000000) := by simp only [q11EdgeS005G038082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (19429340882856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19429340882856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (178013483102486537541441 : Int) * 19429340882856250000000 = (178013483102486537541441 : Int) * 19429340882856250000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P03AtanArgument) = q11EdgeS005G038082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P03AtanMagnitude = q11EdgeS005G038082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P03AtanMagnitude = N3.frac (178013483102486537541441) (19429340882856250000000) := by simp only [q11EdgeS005G038082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (19429340882856250000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 19429340882856250000000 < (178013483102486537541441 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (19429340882856250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 19429340882856250000000 * (178013483102486537541441 : Int) = (19429340882856250000000 : Int) * 1 * (178013483102486537541441 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P03AtanMagnitude) = N3.frac (19429340882856250000000) (178013483102486537541441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P03AtanReduced = N3.frac (19429340882856250000000) (178013483102486537541441) := by simp only [q11EdgeS005G038082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (19429340882856250000000 : Int) * 178013483102486537541441 = (19429340882856250000000 : Int) * 178013483102486537541441 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P03AtanMagnitude) = q11EdgeS005G038082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P03AtanIndex_exact : atIdx q11EdgeS005G038082P03AtanReduced = q11EdgeS005G038082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P03AtanReduced = N3.frac (19429340882856250000000) (178013483102486537541441) := by simp only [q11EdgeS005G038082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (178013483102486537541441 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (19429340882856250000000 : Int) * 8 < (1 : Int) * 178013483102486537541441 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082P03AtanIndex]
theorem q11EdgeS005G038082P03AtanRatio_exact : (q11EdgeS005G038082P03AtanReduced - (q11EdgeS005G038082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P03AtanReduced * ((q11EdgeS005G038082P03AtanIndex : Rat) / 4)) = q11EdgeS005G038082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P03AtanReduced = N3.frac (19429340882856250000000) (178013483102486537541441) := by simp only [q11EdgeS005G038082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((19429340882856250000000 : Int) * 1 - (0 : Int) * 178013483102486537541441) * (178013483102486537541441 : Int) = (19429340882856250000000 : Int) * 178013483102486537541441 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P03AtanReduced - ((q11EdgeS005G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (19429340882856250000000) (178013483102486537541441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19429340882856250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 178013483102486537541441 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P03AtanReduced * ((q11EdgeS005G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P03AtanReduced * ((q11EdgeS005G038082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (19429340882856250000000 : Int) * 1 * (178013483102486537541441 : Int) = (19429340882856250000000 : Int) * 178013483102486537541441 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P03AtanReduced - ((q11EdgeS005G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P03AtanReduced * ((q11EdgeS005G038082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19429340882856250000000) (178013483102486537541441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P03AtanRatio = N3.frac (19429340882856250000000) (178013483102486537541441) := by simp only [q11EdgeS005G038082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (178013483102486537541441 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (19429340882856250000000 : Int) * 178013483102486537541441 = (19429340882856250000000 : Int) * 178013483102486537541441 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P03AtanReduced - ((q11EdgeS005G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P03AtanReduced * ((q11EdgeS005G038082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P03AtanDown_exact : rdn q11EdgeS005G038082P03AtanRatio = q11EdgeS005G038082P03AtanDown := by
  have hBridge1 : q11EdgeS005G038082P03AtanRatio = N3.frac (19429340882856250000000) (178013483102486537541441) := by simp only [q11EdgeS005G038082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (178013483102486537541441 : Nat) := by decide +kernel
  have hInt3 : (120006562696 : Int) * 178013483102486537541441 ≤ (19429340882856250000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (19429340882856250000000 : Int) * 1099511627776 < ((120006562696 : Int)+1) * 178013483102486537541441 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P03AtanRatio) = N3.frac (120006562696) 1099511627776 := root129_rdn_cert (120006562696 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (120006562696 : Int) * 137438953472 = (15000820337 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P03AtanRatio) = q11EdgeS005G038082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P03AtanUp_exact : rup q11EdgeS005G038082P03AtanRatio = q11EdgeS005G038082P03AtanUp := by
  have hBridge1 : q11EdgeS005G038082P03AtanRatio = N3.frac (19429340882856250000000) (178013483102486537541441) := by simp only [q11EdgeS005G038082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (178013483102486537541441 : Nat) := by decide +kernel
  have hInt3 : ((120006562697 : Int)-1) * 178013483102486537541441 < (19429340882856250000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (19429340882856250000000 : Int) * 1099511627776 ≤ (120006562697 : Int) * 178013483102486537541441 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P03AtanRatio) = N3.frac (120006562697) 1099511627776 := root129_rup_cert (120006562697 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P03AtanUp = N3.frac (120006562697) (1099511627776) := by simp only [q11EdgeS005G038082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (120006562697 : Int) * 1099511627776 = (120006562697 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P03AtanRatio) = q11EdgeS005G038082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P03AtanH0 : Rat := ((8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G038082P03AtanH1 : Rat := ((146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G038082P03AtanH2 : Rat := ((4631431144154946788595224538773940430685809849477102551538910588103397 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G038082P03AtanH3 : Rat := ((35000274673853443561534407333705747697229242495 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G038082P03AtanH4 : Rat := ((205758903749217814260503 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G038082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P03AtanP1 : Rat := ((225024610782952793569 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G038082P03AtanP2 : Rat := ((50636075458019394655564543137501127757761 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G038082P03AtanP3 : Rat := ((11394363171517042390031461878700935248542059562036944070639009 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G038082P03AtanP4 : Rat := ((2564012137790234048249296627952270816668256295083121013576969471102112567495733121 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G038082P03AtanP5 : Rat := ((576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G038082P03AtanP6 : Rat := ((129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G038082P03AtanH6_exact : hsum (-q11EdgeS005G038082P03AtanDown ^ 2) 6 0 = q11EdgeS005G038082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge8 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (-225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P03AtanH5_exact : hsum (-q11EdgeS005G038082P03AtanDown ^ 2) 5 1 = q11EdgeS005G038082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge8 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (-225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-225024610782952793569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH6)) = q11EdgeS005G038082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P03AtanDown ^ 2) 5 0 q11EdgeS005G038082P03AtanH6 q11EdgeS005G038082P03AtanH5 q11EdgeS005G038082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58d645cc78e69f8f : q11EdgeS005G038082P03AtanH4 = N3.frac (205758903749217814260503) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanH4_exact : hsum (-q11EdgeS005G038082P03AtanDown ^ 2) 4 2 = q11EdgeS005G038082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge8 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (-225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P03AtanH4 = N3.frac (205758903749217814260503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_58d645cc78e69f8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-225024610782952793569 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-225024610782952793569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH5) = N3.frac (-225024610782952793569) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-225024610782952793569 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205758903749217814260503 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH5)) = N3.frac (205758903749217814260503) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205758903749217814260503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205758903749217814260503 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH5)) = q11EdgeS005G038082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P03AtanDown ^ 2) 4 1 q11EdgeS005G038082P03AtanH5 q11EdgeS005G038082P03AtanH4 q11EdgeS005G038082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91b84e6b27a77d2c : q11EdgeS005G038082P03AtanH3 = N3.frac (35000274673853443561534407333705747697229242495) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanH3_exact : hsum (-q11EdgeS005G038082P03AtanDown ^ 2) 3 3 = q11EdgeS005G038082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge8 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (-225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P03AtanH3 = N3.frac (35000274673853443561534407333705747697229242495) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_91b84e6b27a77d2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P03AtanH4 = N3.frac (205758903749217814260503) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_58d645cc78e69f8f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-225024610782952793569 : Int) * (205758903749217814260503 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-46300817231294784951167201452750989749105207 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH4) = N3.frac (-46300817231294784951167201452750989749105207) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-46300817231294784951167201452750989749105207 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35000274673853443561534407333705747697229242495 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH4)) = N3.frac (35000274673853443561534407333705747697229242495) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35000274673853443561534407333705747697229242495 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35000274673853443561534407333705747697229242495 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH4)) = q11EdgeS005G038082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P03AtanDown ^ 2) 3 2 q11EdgeS005G038082P03AtanH4 q11EdgeS005G038082P03AtanH3 q11EdgeS005G038082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ecfb2a850e74a5a0 : q11EdgeS005G038082P03AtanH2 = N3.frac (4631431144154946788595224538773940430685809849477102551538910588103397) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanH2_exact : hsum (-q11EdgeS005G038082P03AtanDown ^ 2) 2 4 = q11EdgeS005G038082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge8 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (-225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P03AtanH2 = N3.frac (4631431144154946788595224538773940430685809849477102551538910588103397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ecfb2a850e74a5a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P03AtanH3 = N3.frac (35000274673853443561534407333705747697229242495) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_91b84e6b27a77d2c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-225024610782952793569 : Int) * (35000274673853443561534407333705747697229242495 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-7875923185780311166167165010442116704365084345610326162457977514655 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH3) = N3.frac (-7875923185780311166167165010442116704365084345610326162457977514655) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-7875923185780311166167165010442116704365084345610326162457977514655 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4631431144154946788595224538773940430685809849477102551538910588103397 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH3)) = N3.frac (4631431144154946788595224538773940430685809849477102551538910588103397) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4631431144154946788595224538773940430685809849477102551538910588103397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4631431144154946788595224538773940430685809849477102551538910588103397 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH3)) = q11EdgeS005G038082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P03AtanDown ^ 2) 2 3 q11EdgeS005G038082P03AtanH3 q11EdgeS005G038082P03AtanH2 q11EdgeS005G038082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6451c7b7fe3f9102 : q11EdgeS005G038082P03AtanH1 = N3.frac (146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanH1_exact : hsum (-q11EdgeS005G038082P03AtanDown ^ 2) 1 5 = q11EdgeS005G038082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge8 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (-225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P03AtanH1 = N3.frac (146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6451c7b7fe3f9102
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P03AtanH2 = N3.frac (4631431144154946788595224538773940430685809849477102551538910588103397) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ecfb2a850e74a5a0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-225024610782952793569 : Int) * (4631431144154946788595224538773940430685809849477102551538910588103397 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-1042185990581512633212978383621212145384182612296193537765281091540125394558637378568653893 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH2) = N3.frac (-1042185990581512633212978383621212145384182612296193537765281091540125394558637378568653893) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-1042185990581512633212978383621212145384182612296193537765281091540125394558637378568653893 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH2)) = N3.frac (146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH2)) = q11EdgeS005G038082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P03AtanDown ^ 2) 1 4 q11EdgeS005G038082P03AtanH2 q11EdgeS005G038082P03AtanH1 q11EdgeS005G038082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb31d432f0938d86 : q11EdgeS005G038082P03AtanH0 = N3.frac (8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanH0_exact : hsum (-q11EdgeS005G038082P03AtanDown ^ 2) 0 6 = q11EdgeS005G038082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge8 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (-225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P03AtanH0 = N3.frac (8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bb31d432f0938d86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P03AtanH1 = N3.frac (146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6451c7b7fe3f9102
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-225024610782952793569 : Int) * (146006348551064201719290444748430773855518692055463579555031107596229274682107231099045344187 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-32855021754543365553709493990231569471108609846677639090897104826657609667087980759217050956608468430214765133403 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH1) = N3.frac (-32855021754543365553709493990231569471108609846677639090897104826657609667087980759217050956608468430214765133403) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-32855021754543365553709493990231569471108609846677639090897104826657609667087980759217050956608468430214765133403 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH1)) = N3.frac (8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P03AtanDown ^ 2)) * q11EdgeS005G038082P03AtanH1)) = q11EdgeS005G038082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P03AtanDown ^ 2) 0 5 q11EdgeS005G038082P03AtanH1 q11EdgeS005G038082P03AtanH0 q11EdgeS005G038082P03AtanH1_exact hBridge33
theorem q11EdgeS005G038082P03AtanP0_exact : (q11EdgeS005G038082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d304ab38adde5f49 : q11EdgeS005G038082P03AtanP1 = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanP1_exact : (q11EdgeS005G038082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P03AtanP1 = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d304ab38adde5f49
  have hBridge2 : q11EdgeS005G038082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge10 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (225024610782952793569 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P03AtanP0 * (q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (225024610782952793569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (225024610782952793569 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P03AtanP0 * (q11EdgeS005G038082P03AtanDown ^ 2)) = q11EdgeS005G038082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03AtanDown ^ 2) 0 q11EdgeS005G038082P03AtanP0 q11EdgeS005G038082P03AtanP1 q11EdgeS005G038082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fbb414b981395140 : q11EdgeS005G038082P03AtanP2 = N3.frac (50636075458019394655564543137501127757761) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanP2_exact : (q11EdgeS005G038082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P03AtanP2 = N3.frac (50636075458019394655564543137501127757761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fbb414b981395140
  have hBridge2 : q11EdgeS005G038082P03AtanP1 = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_d304ab38adde5f49
  have hBridge3 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge10 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (225024610782952793569 : Int) * (225024610782952793569 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (50636075458019394655564543137501127757761 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P03AtanP1 * (q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (50636075458019394655564543137501127757761) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50636075458019394655564543137501127757761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (50636075458019394655564543137501127757761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P03AtanP1 * (q11EdgeS005G038082P03AtanDown ^ 2)) = q11EdgeS005G038082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03AtanDown ^ 2) 1 q11EdgeS005G038082P03AtanP1 q11EdgeS005G038082P03AtanP2 q11EdgeS005G038082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4f06c19e7931bec0 : q11EdgeS005G038082P03AtanP3 = N3.frac (11394363171517042390031461878700935248542059562036944070639009) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanP3_exact : (q11EdgeS005G038082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P03AtanP3 = N3.frac (11394363171517042390031461878700935248542059562036944070639009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4f06c19e7931bec0
  have hBridge2 : q11EdgeS005G038082P03AtanP2 = N3.frac (50636075458019394655564543137501127757761) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_fbb414b981395140
  have hBridge3 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge10 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50636075458019394655564543137501127757761 : Int) * (225024610782952793569 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (11394363171517042390031461878700935248542059562036944070639009 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P03AtanP2 * (q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (11394363171517042390031461878700935248542059562036944070639009) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11394363171517042390031461878700935248542059562036944070639009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (11394363171517042390031461878700935248542059562036944070639009 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P03AtanP2 * (q11EdgeS005G038082P03AtanDown ^ 2)) = q11EdgeS005G038082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03AtanDown ^ 2) 2 q11EdgeS005G038082P03AtanP2 q11EdgeS005G038082P03AtanP3 q11EdgeS005G038082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd8ad12d4b916829 : q11EdgeS005G038082P03AtanP4 = N3.frac (2564012137790234048249296627952270816668256295083121013576969471102112567495733121) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanP4_exact : (q11EdgeS005G038082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P03AtanP4 = N3.frac (2564012137790234048249296627952270816668256295083121013576969471102112567495733121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fd8ad12d4b916829
  have hBridge2 : q11EdgeS005G038082P03AtanP3 = N3.frac (11394363171517042390031461878700935248542059562036944070639009) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_4f06c19e7931bec0
  have hBridge3 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge10 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11394363171517042390031461878700935248542059562036944070639009 : Int) * (225024610782952793569 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (2564012137790234048249296627952270816668256295083121013576969471102112567495733121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P03AtanP3 * (q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (2564012137790234048249296627952270816668256295083121013576969471102112567495733121) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2564012137790234048249296627952270816668256295083121013576969471102112567495733121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (2564012137790234048249296627952270816668256295083121013576969471102112567495733121 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P03AtanP3 * (q11EdgeS005G038082P03AtanDown ^ 2)) = q11EdgeS005G038082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03AtanDown ^ 2) 3 q11EdgeS005G038082P03AtanP3 q11EdgeS005G038082P03AtanP4 q11EdgeS005G038082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_771b95f856e96cf1 : q11EdgeS005G038082P03AtanP5 = N3.frac (576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanP5_exact : (q11EdgeS005G038082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P03AtanP5 = N3.frac (576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_771b95f856e96cf1
  have hBridge2 : q11EdgeS005G038082P03AtanP4 = N3.frac (2564012137790234048249296627952270816668256295083121013576969471102112567495733121) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fd8ad12d4b916829
  have hBridge3 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge10 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2564012137790234048249296627952270816668256295083121013576969471102112567495733121 : Int) * (225024610782952793569 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P03AtanP4 * (q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P03AtanP4 * (q11EdgeS005G038082P03AtanDown ^ 2)) = q11EdgeS005G038082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03AtanDown ^ 2) 4 q11EdgeS005G038082P03AtanP4 q11EdgeS005G038082P03AtanP5 q11EdgeS005G038082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_23e78b74d1a12cc3 : q11EdgeS005G038082P03AtanP6 = N3.frac (129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanP6_exact : (q11EdgeS005G038082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P03AtanP6 = N3.frac (129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_23e78b74d1a12cc3
  have hBridge2 : q11EdgeS005G038082P03AtanP5 = N3.frac (576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_771b95f856e96cf1
  have hBridge3 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15000820337 : Int) * (15000820337 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (225024610782952793569 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P03AtanDown ^ 2) = (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanDown) := pow_two q11EdgeS005G038082P03AtanDown
  have hBridge10 : (q11EdgeS005G038082P03AtanDown ^ 2) = N3.frac (225024610782952793569) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (576965833349014144543706659082401567729717960088768539022361856856034175277253474195395123574629098849 : Int) * (225024610782952793569 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P03AtanP5 * (q11EdgeS005G038082P03AtanDown ^ 2)) = N3.frac (129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P03AtanP5 * (q11EdgeS005G038082P03AtanDown ^ 2)) = q11EdgeS005G038082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P03AtanDown ^ 2) 5 q11EdgeS005G038082P03AtanP5 q11EdgeS005G038082P03AtanP6 q11EdgeS005G038082P03AtanP5_exact hBridge19
def q11EdgeS005G038082P03AtanSeries : QI := ⟨((30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Rat) / (45045 * 2 ^ 481)), ((30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G038082P03AtanShifted : QI := ⟨((30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Rat) / (45045 * 2 ^ 481)), ((30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G038082P03AtanPositive : QI := ⟨((7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139 : Rat) / (859165191650390625 * 2 ^ 481)), ((7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS005G038082P03AtanValue : QI := ⟨((-803787710161 : Rat) / 549755813888), ((-50236731885 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_738a623045fb6498 : q11EdgeS005G038082P03AtanSeries.lo = N3.frac (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32224e481ca25498 : q11EdgeS005G038082P03AtanSeries.hi = N3.frac (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanSeries_exact : atser q11EdgeS005G038082P03AtanRatio = q11EdgeS005G038082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P03AtanRatio q11EdgeS005G038082P03AtanDown q11EdgeS005G038082P03AtanUp q11EdgeS005G038082P03AtanH0 q11EdgeS005G038082P03AtanP6 q11EdgeS005G038082P03AtanSeries
    q11EdgeS005G038082P03AtanDown_exact q11EdgeS005G038082P03AtanUp_exact q11EdgeS005G038082P03AtanH0_exact q11EdgeS005G038082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P03AtanDown = N3.frac (15000820337) (137438953472) := by simp only [q11EdgeS005G038082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P03AtanUp = N3.frac (120006562697) (1099511627776) := by simp only [q11EdgeS005G038082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P03AtanH0 = N3.frac (8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bb31d432f0938d86
  have hBridge7 : q11EdgeS005G038082P03AtanP6 = N3.frac (129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_23e78b74d1a12cc3
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (15000820337 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15000820337 : Int) * (8300149828740260740314629980313822497582193182887866593357884428725065164883561114000941187152292452919575639310757 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (124509056351113970403994377187321498163939096826927069584185861857714584507035581795887693997375031743927585275582580268465109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanH0) = N3.frac (124509056351113970403994377187321498163939096826927069584185861857714584507035581795887693997375031743927585275582580268465109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15000820337 : Int) * (129831512084423912774907946357010258188402582998418543865750132966501920424257657889824454201277985421663496086861592502081 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1947579186859487491682953225015144543550210244586007331659271192364356147649759942601667177942455895103679292470313295309423379621297 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanP6) = N3.frac (1947579186859487491682953225015144543550210244586007331659271192364356147649759942601667177942455895103679292470313295309423379621297) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1947579186859487491682953225015144543550210244586007331659271192364356147649759942601667177942455895103679292470313295309423379621297 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1947579186859487491682953225015144543550210244586007331659271192364356147649759942601667177942455895103679292470313295309423379621297 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanP6) / (13 : Rat)) = N3.frac (1947579186859487491682953225015144543550210244586007331659271192364356147649759942601667177942455895103679292470313295309423379621297) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((124509056351113970403994377187321498163939096826927069584185861857714584507035581795887693997375031743927585275582580268465109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1947579186859487491682953225015144543550210244586007331659271192364356147649759942601667177942455895103679292470313295309423379621297 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanH0) - ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanP6) / (13 : Rat))) = N3.frac (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((124509056351113970403994377187321498163939096826927069584185861857714584507035581795887693997375031743927585275582580268465109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1947579186859487491682953225015144543550210244586007331659271192364356147649759942601667177942455895103679292470313295309423379621297 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (30574824515370632551878840872524951203124657984991666548626697864440598474874346416343049905824632900333392697276285372319197992188376591854084303033 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanH0) + ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanP6) / (13 : Rat))) = N3.frac (30574824515370632551878840872524951203124657984991666548626697864440598474874346416343049905824632900333392697276285372319197992188376591854084303033) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((120006562697 : Int) * 137438953472 - (15000820337 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P03AtanUp - q11EdgeS005G038082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((30574824515370632551878840872524951203124657984991666548626697864440598474874346416343049905824632900333392697276285372319197992188376591854084303033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanH0) + ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P03AtanUp - q11EdgeS005G038082P03AtanDown)) = N3.frac (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082P03AtanSeries.lo = N3.frac (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_738a623045fb6498
  have hBridge52 : q11EdgeS005G038082P03AtanSeries.hi = N3.frac (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32224e481ca25498
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanH0) - ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanP6) / (13 : Rat))) = q11EdgeS005G038082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanH0) + ((q11EdgeS005G038082P03AtanDown * q11EdgeS005G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P03AtanUp - q11EdgeS005G038082P03AtanDown)) = q11EdgeS005G038082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a445505e24d5e263 : q11EdgeS005G038082P03AtanShifted.lo = N3.frac (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cbcd3cf255c2730 : q11EdgeS005G038082P03AtanShifted.hi = N3.frac (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanShifted_exact : atanS q11EdgeS005G038082P03AtanReduced = q11EdgeS005G038082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P03AtanReduced q11EdgeS005G038082P03AtanRatio q11EdgeS005G038082P03AtanIndex q11EdgeS005G038082P03AtanSeries q11EdgeS005G038082P03AtanShifted
    q11EdgeS005G038082P03AtanIndex_exact q11EdgeS005G038082P03AtanRatio_exact q11EdgeS005G038082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P03AtanSeries.lo = N3.frac (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_738a623045fb6498
  have hBridge5 : q11EdgeS005G038082P03AtanSeries.hi = N3.frac (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32224e481ca25498
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082P03AtanSeries.lo) = N3.frac (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082P03AtanSeries.hi) = N3.frac (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082P03AtanShifted.lo = N3.frac (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a445505e24d5e263
  have hBridge17 : q11EdgeS005G038082P03AtanShifted.hi = N3.frac (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5cbcd3cf255c2730
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082P03AtanSeries.lo) = q11EdgeS005G038082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082P03AtanSeries.hi) = q11EdgeS005G038082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9b1adb83030090eb : q11EdgeS005G038082P03AtanPositive.lo = N3.frac (7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d459cfabf6716c8 : q11EdgeS005G038082P03AtanPositive.hi = N3.frac (7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P03AtanPositive_exact : atanP q11EdgeS005G038082P03AtanMagnitude = q11EdgeS005G038082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P03AtanMagnitude q11EdgeS005G038082P03AtanReduced q11EdgeS005G038082P03AtanShifted q11EdgeS005G038082P03AtanPositive
    q11EdgeS005G038082P03AtanReduced_exact q11EdgeS005G038082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P03AtanMagnitude = N3.frac (178013483102486537541441) (19429340882856250000000) := by simp only [q11EdgeS005G038082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (19429340882856250000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 19429340882856250000000 < (178013483102486537541441 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P03AtanShifted.lo = N3.frac (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a445505e24d5e263
  have hBridge24 : q11EdgeS005G038082P03AtanShifted.hi = N3.frac (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5cbcd3cf255c2730
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (30574824515626417320128025344281156600986495205694477291534199755263877584421939359570143729701416305641216758297258401895403148321314608497529202873 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P03AtanShifted.hi) = N3.frac (7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (30574824515357135828113904624207588337275303033304863591631716833632199725511261428239837069422403346790251477923216874822378721051882287833308714823 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P03AtanShifted.lo) = N3.frac (7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P03AtanPositive.lo = N3.frac (7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b1adb83030090eb
  have hBridge46 : q11EdgeS005G038082P03AtanPositive.hi = N3.frac (7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5d459cfabf6716c8
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P03AtanShifted.hi) = q11EdgeS005G038082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P03AtanShifted.lo) = q11EdgeS005G038082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P03AtanValue_exact : atanI q11EdgeS005G038082P03AtanArgument = q11EdgeS005G038082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P03AtanArgument q11EdgeS005G038082P03AtanMagnitude q11EdgeS005G038082P03AtanPositive q11EdgeS005G038082P03AtanValue
    q11EdgeS005G038082P03AtanMagnitude_exact q11EdgeS005G038082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P03AtanArgument = N3.frac (-178013483102486537541441) (19429340882856250000000) := by simp only [q11EdgeS005G038082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (19429340882856250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-178013483102486537541441 : Int) * 1 < (0 : Int) * 19429340882856250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P03AtanPositive.lo = N3.frac (7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9b1adb83030090eb
  have hBridge10 : q11EdgeS005G038082P03AtanPositive.hi = N3.frac (7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5d459cfabf6716c8
  have hBridge11 : (-q11EdgeS005G038082P03AtanPositive.hi) = N3.frac (-7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1607575420322 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (-7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4930923180530132735822217506785106708085942206033504350685503246490698324945339093225159787314041080914908486076645361709296022456218614676271396588595402088906752 rfl
  have hInt14 : (-7842889906500109910536293786233758330046645085969864204351557670316646620608282049680438049612013249702008957671395371254392568994338995622112230809382725240913173 : Int) * 1099511627776 < ((-1607575420322 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 433272202503004397302479118582369802627467345066029702752711064968838035800523576083280932767097371267647823141332594235736252342118971216285403411404597911093247 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P03AtanPositive.hi)) = N3.frac (-1607575420322) 1099511627776 := root129_rdn_cert (-1607575420322 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P03AtanPositive.lo) = N3.frac (-7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1607575420320 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (-7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5213970022390944552671101302150997043204604917032617130706424475188594349829698527900957978978478287166242094473478780038897728836032542555932102606032107141595135 rfl
  have hInt19 : (-7842889906494973773653124376394826159858942284369409006782150417909665836882253889894336606129988553686953164586316340540701458986231430048468069037708847370044139 : Int) * 1099511627776 ≤ (-1607575420320 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 150225360642192580453595323216479467508804634066916922731789836270942010916164141407482741102660165016314214744499175906134545962305043336624697393967892858404864 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P03AtanPositive.lo)) = N3.frac (-1607575420320) 1099511627776 := root129_rup_cert (-1607575420320 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P03AtanValue.lo = N3.frac (-803787710161) (549755813888) := by simp only [q11EdgeS005G038082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P03AtanValue.hi = N3.frac (-50236731885) (34359738368) := by simp only [q11EdgeS005G038082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1607575420322 : Int) * 549755813888 = (-803787710161 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P03AtanPositive.hi)) = q11EdgeS005G038082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1607575420320 : Int) * 34359738368 = (-50236731885 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P03AtanPositive.lo)) = q11EdgeS005G038082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P03 : EV := ⟨⟨((115995725203 : Rat) / 137438953472), ((463982900813 : Rat) / 549755813888)⟩, ⟨((-556773110419 : Rat) / 2199023255552), ((-556773110417 : Rat) / 2199023255552)⟩, ⟨((-803787710161 : Rat) / 549755813888), ((-50236731885 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G038082P03AtU_exact : edge q11EdgeS005G038082P03U q11EdgeS005G038082Y = q11EdgeS005G038082P03 := by
  refine q11Edge082_exact q11EdgeS005G038082P03U q11EdgeS005G038082Y q11EdgeS005G038082P03LogArgument q11EdgeS005G038082P03AtanArgument q11EdgeS005G038082P03LogValue q11EdgeS005G038082P03AtanValue q11EdgeS005G038082P03
    q11EdgeS005G038082P03LogArgument_exact q11EdgeS005G038082P03AtanArgument_exact q11EdgeS005G038082P03LogValue_exact q11EdgeS005G038082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P03U = N3.frac (-178013483102486537541441) (230666177247789651111250) := by simp only [q11EdgeS005G038082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (230666177247789651111250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-178013483102486537541441 : Int) * 1 < (0 : Int) * 230666177247789651111250 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P03LogValue.lo = N3.frac (-556773110419) (1099511627776) := by simp only [q11EdgeS005G038082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P03LogValue.hi = N3.frac (-556773110417) (1099511627776) := by simp only [q11EdgeS005G038082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-556773110419 : Int) * (2199023255552 : Int) = (-556773110419 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.lo) = N3.frac (-556773110419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-556773110417 : Int) * (2199023255552 : Int) = (-556773110417 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.hi) = N3.frac (-556773110417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P03AtanValue.lo = N3.frac (-803787710161) (549755813888) := by simp only [q11EdgeS005G038082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P03AtanValue.hi = N3.frac (-50236731885) (34359738368) := by simp only [q11EdgeS005G038082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-556773110417 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2755796365969 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2755796365969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (230666177247789651111250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-178013483102486537541441 : Int) * (-2755796365969 : Int) * (507240288037169069982755229532160000 : Int) = (490568909827316387744448599539621329 : Int) * 230666177247789651111250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.hi) - (1 : Rat))) = N3.frac (490568909827316387744448599539621329) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-803787710161 : Int) * (1585125900116153343696110092288 : Int) = (-195213317727106591610341953125 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P03AtanValue.lo) = N3.frac (-195213317727106591610341953125) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((490568909827316387744448599539621329 : Int) * 1585125900116153343696110092288 + (-195213317727106591610341953125 : Int) * 507240288037169069982755229532160000) * (507240288037169069982755229532160000 : Int) = (428100648154642278429139174539621329 : Int) * 507240288037169069982755229532160000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P03AtanValue.lo)) = N3.frac (428100648154642278429139174539621329) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-556773110419 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2755796365971 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2755796365971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (230666177247789651111250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-178013483102486537541441 : Int) * (-2755796365971 : Int) * (507240288037169069982755229532160000 : Int) = (490568909827672414710653572614704211 : Int) * 230666177247789651111250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.lo) - (1 : Rat))) = N3.frac (490568909827672414710653572614704211) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (99070368757259583981006880768 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-50236731885 : Int) * (99070368757259583981006880768 : Int) = (-12200832357928982803081640625 : Int) * 184532941798231720889 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P03AtanValue.hi) = N3.frac (-12200832357928982803081640625) (99070368757259583981006880768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (99070368757259583981006880768 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (39018483695166851537135017656320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((490568909827672414710653572614704211 : Int) * 99070368757259583981006880768 + (-12200832357928982803081640625 : Int) * 507240288037169069982755229532160000) * (39018483695166851537135017656320000 : Int) = (32930819088852001750682736354977247 : Int) * 507240288037169069982755229532160000 * 99070368757259583981006880768 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P03AtanValue.hi)) = N3.frac (32930819088852001750682736354977247) (39018483695166851537135017656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (507240288037169069982755229532160000 : Nat) := by decide +kernel
  have hInt79 : (927965801624 : Int) * 507240288037169069982755229532160000 ≤ (428100648154642278429139174539621329 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (428100648154642278429139174539621329 : Int) * 1099511627776 < ((927965801624 : Int)+1) * 507240288037169069982755229532160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P03AtanValue.lo))) = N3.frac (927965801624) 1099511627776 := root129_rdn_cert (927965801624 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (39018483695166851537135017656320000 : Nat) := by decide +kernel
  have hInt83 : ((927965801626 : Int)-1) * 39018483695166851537135017656320000 < (32930819088852001750682736354977247 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (32930819088852001750682736354977247 : Int) * 1099511627776 ≤ (927965801626 : Int) * 39018483695166851537135017656320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P03AtanValue.hi))) = N3.frac (927965801626) 1099511627776 := root129_rup_cert (927965801626 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P03.g.lo = N3.frac (115995725203) (137438953472) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (927965801624 : Int) * 137438953472 = (115995725203 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P03AtanValue.lo))) = q11EdgeS005G038082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P03.g.hi = N3.frac (463982900813) (549755813888) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (927965801626 : Int) * 549755813888 = (463982900813 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P03AtanValue.hi))) = q11EdgeS005G038082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P03.l.lo = N3.frac (-556773110419) (2199023255552) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-556773110419 : Int) * 2199023255552 = (-556773110419 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.lo) = q11EdgeS005G038082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P03.l.hi = N3.frac (-556773110417) (2199023255552) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-556773110417 : Int) * 2199023255552 = (-556773110417 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P03LogValue.hi) = q11EdgeS005G038082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P03.a.lo = N3.frac (-803787710161) (549755813888) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-803787710161 : Int) * 549755813888 = (-803787710161 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P03AtanValue.lo = q11EdgeS005G038082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P03.a.hi = N3.frac (-50236731885) (34359738368) := by simp only [q11EdgeS005G038082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-50236731885 : Int) * 34359738368 = (-50236731885 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P03AtanValue.hi = q11EdgeS005G038082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P03_exact : edge (q11EdgeS005G038082X - pinnedEdge 3) q11EdgeS005G038082Y = q11EdgeS005G038082P03 := by
  rw [q11EdgeS005G038082P03U_exact]
  exact q11EdgeS005G038082P03AtU_exact

end Li2Lean.P0.Q11Data
end
