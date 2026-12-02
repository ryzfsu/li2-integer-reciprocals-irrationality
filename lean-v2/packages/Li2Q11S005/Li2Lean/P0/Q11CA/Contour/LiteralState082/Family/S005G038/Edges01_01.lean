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

def q11EdgeS005G038082P01U : Rat := ((-240693877581078249527257 : Rat) / 461332354495579302222500)
def q11EdgeS005G038082P01LogArgument : Rat := ((59443539853583999912570373740689149943985944049 : Rat) / 212827541304434848421565558321339993439506250000)
def q11EdgeS005G038082P01AtanArgument : Rat := ((-240693877581078249527257 : Rat) / 38858681765712500000000)
theorem q11EdgeS005G038082P01U_exact : q11EdgeS005G038082X - pinnedEdge 1 = q11EdgeS005G038082P01U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (12 : Int) * 922664708991158604445000) * (461332354495579302222500 : Int) = (-240693877581078249527257 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 1) = N3.frac (-240693877581078249527257) (461332354495579302222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P01U = N3.frac (-240693877581078249527257) (461332354495579302222500) := by simp only [q11EdgeS005G038082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-240693877581078249527257 : Int) * 461332354495579302222500 = (-240693877581078249527257 : Int) * 461332354495579302222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 1) = q11EdgeS005G038082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P01LogArgument_exact : q11EdgeS005G038082P01U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P01LogArgument := by
  have hBridge1 : q11EdgeS005G038082P01U = N3.frac (-240693877581078249527257) (461332354495579302222500) := by simp only [q11EdgeS005G038082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-240693877581078249527257 : Int) * (-240693877581078249527257 : Int) * (212827541304434848421565558321339993439506250000 : Int) = (57933542705015082775829741084439149943985944049 : Int) * 461332354495579302222500 * 461332354495579302222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P01U * q11EdgeS005G038082P01U) = N3.frac (57933542705015082775829741084439149943985944049) (212827541304434848421565558321339993439506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01U ^ 2) = (q11EdgeS005G038082P01U * q11EdgeS005G038082P01U) := pow_two q11EdgeS005G038082P01U
  have hBridge8 : (q11EdgeS005G038082P01U ^ 2) = N3.frac (57933542705015082775829741084439149943985944049) (212827541304434848421565558321339993439506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((57933542705015082775829741084439149943985944049 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 212827541304434848421565558321339993439506250000) * (212827541304434848421565558321339993439506250000 : Int) = (59443539853583999912570373740689149943985944049 : Int) * 212827541304434848421565558321339993439506250000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P01U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (59443539853583999912570373740689149943985944049) (212827541304434848421565558321339993439506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P01LogArgument = N3.frac (59443539853583999912570373740689149943985944049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59443539853583999912570373740689149943985944049 : Int) * 212827541304434848421565558321339993439506250000 = (59443539853583999912570373740689149943985944049 : Int) * 212827541304434848421565558321339993439506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P01U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P01AtanArgument_exact : q11EdgeS005G038082P01U / q11EdgeS005G038082Y = q11EdgeS005G038082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P01U = N3.frac (-240693877581078249527257) (461332354495579302222500) := by simp only [q11EdgeS005G038082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-240693877581078249527257 : Int) * 184532941798231720889 * (38858681765712500000000 : Int) = (-240693877581078249527257 : Int) * 461332354495579302222500 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P01U / q11EdgeS005G038082Y) = N3.frac (-240693877581078249527257) (38858681765712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P01AtanArgument = N3.frac (-240693877581078249527257) (38858681765712500000000) := by simp only [q11EdgeS005G038082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-240693877581078249527257 : Int) * 38858681765712500000000 = (-240693877581078249527257 : Int) * 38858681765712500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P01U / q11EdgeS005G038082Y) = q11EdgeS005G038082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P01LogK : Int := -2
def q11EdgeS005G038082P01LogDown : Rat := ((1228391078797 : Rat) / 1099511627776)
def q11EdgeS005G038082P01LogUp : Rat := ((614195539399 : Rat) / 549755813888)
def q11EdgeS005G038082P01LogY : Rat := ((128879451021 : Rat) / 2327902706573)
theorem q11EdgeS005G038082P01LogK_exact : logRed q11EdgeS005G038082P01LogArgument = q11EdgeS005G038082P01LogK := by
  have hBridge1 : q11EdgeS005G038082P01LogArgument = N3.frac (59443539853583999912570373740689149943985944049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (212827541304434848421565558321339993439506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-82054169421462516837877484045769481515927721551 : Int) * 59443539853583999912570373740689149943985944049 + (22918040871319329870878309226205970051291295574 : Int) * 212827541304434848421565558321339993439506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P01LogArgument.num = (59443539853583999912570373740689149943985944049 : Int) ∧ q11EdgeS005G038082P01LogArgument.den = (212827541304434848421565558321339993439506250000 : Nat) := N3.canonical hInt2 (-82054169421462516837877484045769481515927721551) (22918040871319329870878309226205970051291295574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 155 ≤ 59443539853583999912570373740689149943985944049 := by decide +kernel
  have hInt6 : (59443539853583999912570373740689149943985944049 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 59443539853583999912570373740689149943985944049 = 155 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 157 ≤ 212827541304434848421565558321339993439506250000 := by decide +kernel
  have hInt9 : (212827541304434848421565558321339993439506250000 : Nat) < 2 ^ (157 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 212827541304434848421565558321339993439506250000 = 157 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (59443539853583999912570373740689149943985944049 : Int) * 4 * (53206885326108712105391389580334998359876562500 : Int) = (59443539853583999912570373740689149943985944049 : Int) * 212827541304434848421565558321339993439506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P01LogArgument / pow2z (-2 : Int)) = N3.frac (59443539853583999912570373740689149943985944049) (53206885326108712105391389580334998359876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (53206885326108712105391389580334998359876562500 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (59443539853583999912570373740689149943985944049 : Int) * 3 ≤ (4 : Int) * 53206885326108712105391389580334998359876562500 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P01LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (53206885326108712105391389580334998359876562500 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 53206885326108712105391389580334998359876562500 ≤ (59443539853583999912570373740689149943985944049 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082P01LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (155 : Int) - 157 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P01LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 59443539853583999912570373740689149943985944049 : Int) - (Nat.log2 212827541304434848421565558321339993439506250000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G038082P01LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS005G038082P01LogDown_exact : rdn (q11EdgeS005G038082P01LogArgument / pow2z q11EdgeS005G038082P01LogK) = q11EdgeS005G038082P01LogDown := by
  have hInt1 : (-2 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G038082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G038082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G038082P01LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G038082P01LogArgument = N3.frac (59443539853583999912570373740689149943985944049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (59443539853583999912570373740689149943985944049 : Int) * 4 * (53206885326108712105391389580334998359876562500 : Int) = (59443539853583999912570373740689149943985944049 : Int) * 212827541304434848421565558321339993439506250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P01LogArgument / pow2z q11EdgeS005G038082P01LogK) = N3.frac (59443539853583999912570373740689149943985944049) (53206885326108712105391389580334998359876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (53206885326108712105391389580334998359876562500 : Nat) := by decide +kernel
  have hInt18 : (1228391078797 : Int) * 53206885326108712105391389580334998359876562500 ≤ (59443539853583999912570373740689149943985944049 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (59443539853583999912570373740689149943985944049 : Int) * 1099511627776 < ((1228391078797 : Int)+1) * 53206885326108712105391389580334998359876562500 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G038082P01LogArgument / pow2z q11EdgeS005G038082P01LogK)) = N3.frac (1228391078797) 1099511627776 := root129_rdn_cert (1228391078797 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P01LogDown = N3.frac (1228391078797) (1099511627776) := by simp only [q11EdgeS005G038082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1228391078797 : Int) * 1099511627776 = (1228391078797 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G038082P01LogArgument / pow2z q11EdgeS005G038082P01LogK)) = q11EdgeS005G038082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G038082P01LogUp_exact : rup (q11EdgeS005G038082P01LogArgument / pow2z q11EdgeS005G038082P01LogK) = q11EdgeS005G038082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G038082P01LogK = pow2z (-2 : Int) := by simp only [q11EdgeS005G038082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G038082P01LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G038082P01LogArgument = N3.frac (59443539853583999912570373740689149943985944049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53206885326108712105391389580334998359876562500 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (59443539853583999912570373740689149943985944049 : Int) * 4 * (53206885326108712105391389580334998359876562500 : Int) = (59443539853583999912570373740689149943985944049 : Int) * 212827541304434848421565558321339993439506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P01LogArgument / pow2z q11EdgeS005G038082P01LogK) = N3.frac (59443539853583999912570373740689149943985944049) (53206885326108712105391389580334998359876562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (53206885326108712105391389580334998359876562500 : Nat) := by decide +kernel
  have hInt25 : ((1228391078798 : Int)-1) * 53206885326108712105391389580334998359876562500 < (59443539853583999912570373740689149943985944049 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (59443539853583999912570373740689149943985944049 : Int) * 1099511627776 ≤ (1228391078798 : Int) * 53206885326108712105391389580334998359876562500 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G038082P01LogArgument / pow2z q11EdgeS005G038082P01LogK)) = N3.frac (1228391078798) 1099511627776 := root129_rup_cert (1228391078798 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G038082P01LogUp = N3.frac (614195539399) (549755813888) := by simp only [q11EdgeS005G038082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1228391078798 : Int) * 549755813888 = (614195539399 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G038082P01LogArgument / pow2z q11EdgeS005G038082P01LogK)) = q11EdgeS005G038082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G038082P01LogY_exact : logCoordinate q11EdgeS005G038082P01LogDown = q11EdgeS005G038082P01LogY := by
  have hBridge1 : q11EdgeS005G038082P01LogDown = N3.frac (1228391078797) (1099511627776) := by simp only [q11EdgeS005G038082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1228391078797 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (128879451021 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P01LogDown - (1 : Rat)) = N3.frac (128879451021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1228391078797 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2327902706573 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P01LogDown + (1 : Rat)) = N3.frac (2327902706573) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (128879451021 : Int) * 1099511627776 * (2327902706573 : Int) = (128879451021 : Int) * 1099511627776 * (2327902706573 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P01LogDown - (1 : Rat)) / (q11EdgeS005G038082P01LogDown + (1 : Rat))) = N3.frac (128879451021) (2327902706573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P01LogDown = ((q11EdgeS005G038082P01LogDown - (1 : Rat)) / (q11EdgeS005G038082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P01LogDown = N3.frac (128879451021) (2327902706573) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128879451021 : Int) * 2327902706573 = (128879451021 : Int) * 2327902706573 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P01LogDown = q11EdgeS005G038082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P01LogH0 : Rat := ((1801164107761171606510673796639636618653244630235238271900275336150964400116358139470282882371008546260260371405063730201080428 : Rat) / 1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865)
def q11EdgeS005G038082P01LogH1 : Rat := ((332643489936045653614449950888496371376203197490312127237435011064995978963948916955873082054421044929 : Rat) / 996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555)
def q11EdgeS005G038082P01LogH2 : Rat := ((12280942990022978453236809756625422003644876202659392539866932715171552536928 : Rat) / 61270254043594882490179541446409250735348051390328351401934357497933680766265)
def q11EdgeS005G038082P01LogH3 : Rat := ((323808817941835223075895063842542264414787894999335 : Rat) / 2261257530632648049357266156553902240589522151398557)
def q11EdgeS005G038082P01LogH4 : Rat := ((59759930340028157352929588 : Rat) / 536493970115719994803028571)
def q11EdgeS005G038082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P01LogP1 : Rat := ((16609912895474337942441 : Rat) / 5419131011269898937404329)
def q11EdgeS005G038082P01LogP2 : Rat := ((275889206395244704838702063837029161429038481 : Rat) / 29366980917307117524120339695505223903760027940241)
def q11EdgeS005G038082P01LogP3 : Rat := ((4582495687026556208084027057089674140656699538991478247306552072121 : Rat) / 159143516996350344130336471289374677234670263351502211433595733760866703289)
def q11EdgeS005G038082P01LogP4 : Rat := ((76114854205397931743526117628151292125339045914341373518916269324771966760362900178787361 : Rat) / 862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081)
def q11EdgeS005G038082P01LogP5 : Rat := ((1264261098403388248406109444899978100441463198025004694362385582931463420611135249663865375522197562851196288201 : Rat) / 4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649)
def q11EdgeS005G038082P01LogP6 : Rat := ((20999266721616989387016962277597271187607977038752827292439926558488626221061696892034623561528891397031679191451467476695678785438641 : Rat) / 25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521)
theorem q11EdgeS005G038082P01LogH6_exact : hsum (q11EdgeS005G038082P01LogY ^ 2) 6 0 = q11EdgeS005G038082P01LogH6 := by
  have hBridge1 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge8 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P01LogH5_exact : hsum (q11EdgeS005G038082P01LogY ^ 2) 5 1 = q11EdgeS005G038082P01LogH5 := by
  have hBridge1 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge8 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16609912895474337942441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5419131011269898937404329 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH6)) = q11EdgeS005G038082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 5 0 q11EdgeS005G038082P01LogH6 q11EdgeS005G038082P01LogH5 q11EdgeS005G038082P01LogH6_exact hBridge32
theorem q11EdgeS005G038082P01LogH4_exact : hsum (q11EdgeS005G038082P01LogY ^ 2) 4 2 = q11EdgeS005G038082P01LogH4 := by
  have hBridge1 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge8 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P01LogH4 = N3.frac (59759930340028157352929588) (536493970115719994803028571) := by simp only [q11EdgeS005G038082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59610441123968888311447619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16609912895474337942441 : Int) * (1 : Int) * (59610441123968888311447619 : Int) = (16609912895474337942441 : Int) * 5419131011269898937404329 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH5) = N3.frac (16609912895474337942441) (59610441123968888311447619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59610441123968888311447619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (536493970115719994803028571 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59610441123968888311447619 + (16609912895474337942441 : Int) * 9) * (536493970115719994803028571 : Int) = (59759930340028157352929588 : Int) * 9 * 59610441123968888311447619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH5)) = N3.frac (59759930340028157352929588) (536493970115719994803028571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (536493970115719994803028571 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (536493970115719994803028571 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59759930340028157352929588 : Int) * 536493970115719994803028571 = (59759930340028157352929588 : Int) * 536493970115719994803028571 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH5)) = q11EdgeS005G038082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 4 1 q11EdgeS005G038082P01LogH5 q11EdgeS005G038082P01LogH4 q11EdgeS005G038082P01LogH5_exact hBridge32
theorem q11EdgeS005G038082P01LogH3_exact : hsum (q11EdgeS005G038082P01LogY ^ 2) 3 3 = q11EdgeS005G038082P01LogH3 := by
  have hBridge1 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge8 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P01LogH3 = N3.frac (323808817941835223075895063842542264414787894999335) (2261257530632648049357266156553902240589522151398557) := by simp only [q11EdgeS005G038082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P01LogH4 = N3.frac (59759930340028157352929588) (536493970115719994803028571) := by simp only [q11EdgeS005G038082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (536493970115719994803028571 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (323036790090378292765323736650557462941360307342651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16609912895474337942441 : Int) * (59759930340028157352929588 : Int) * (323036790090378292765323736650557462941360307342651 : Int) = (110289693065275758653046741712114496203941093812 : Int) * 5419131011269898937404329 * 536493970115719994803028571 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH4) = N3.frac (110289693065275758653046741712114496203941093812) (323036790090378292765323736650557462941360307342651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (323036790090378292765323736650557462941360307342651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2261257530632648049357266156553902240589522151398557 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 323036790090378292765323736650557462941360307342651 + (110289693065275758653046741712114496203941093812 : Int) * 7) * (2261257530632648049357266156553902240589522151398557 : Int) = (323808817941835223075895063842542264414787894999335 : Int) * 7 * 323036790090378292765323736650557462941360307342651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH4)) = N3.frac (323808817941835223075895063842542264414787894999335) (2261257530632648049357266156553902240589522151398557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2261257530632648049357266156553902240589522151398557 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2261257530632648049357266156553902240589522151398557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (323808817941835223075895063842542264414787894999335 : Int) * 2261257530632648049357266156553902240589522151398557 = (323808817941835223075895063842542264414787894999335 : Int) * 2261257530632648049357266156553902240589522151398557 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH4)) = q11EdgeS005G038082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 3 2 q11EdgeS005G038082P01LogH4 q11EdgeS005G038082P01LogH3 q11EdgeS005G038082P01LogH4_exact hBridge32
theorem q11EdgeS005G038082P01LogH2_exact : hsum (q11EdgeS005G038082P01LogY ^ 2) 2 4 = q11EdgeS005G038082P01LogH2 := by
  have hBridge1 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge8 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P01LogH2 = N3.frac (12280942990022978453236809756625422003644876202659392539866932715171552536928) (61270254043594882490179541446409250735348051390328351401934357497933680766265) := by simp only [q11EdgeS005G038082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P01LogH3 = N3.frac (323808817941835223075895063842542264414787894999335) (2261257530632648049357266156553902240589522151398557) := by simp only [q11EdgeS005G038082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2261257530632648049357266156553902240589522151398557 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12254050808718976498035908289281850147069610278065670280386871499586736153253 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16609912895474337942441 : Int) * (323808817941835223075895063842542264414787894999335 : Int) * (12254050808718976498035908289281850147069610278065670280386871499586736153253 : Int) = (5378436260800391040180293468714371315053184918744451896012243116963276735 : Int) * 5419131011269898937404329 * 2261257530632648049357266156553902240589522151398557 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH3) = N3.frac (5378436260800391040180293468714371315053184918744451896012243116963276735) (12254050808718976498035908289281850147069610278065670280386871499586736153253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12254050808718976498035908289281850147069610278065670280386871499586736153253 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61270254043594882490179541446409250735348051390328351401934357497933680766265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12254050808718976498035908289281850147069610278065670280386871499586736153253 + (5378436260800391040180293468714371315053184918744451896012243116963276735 : Int) * 5) * (61270254043594882490179541446409250735348051390328351401934357497933680766265 : Int) = (12280942990022978453236809756625422003644876202659392539866932715171552536928 : Int) * 5 * 12254050808718976498035908289281850147069610278065670280386871499586736153253 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH3)) = N3.frac (12280942990022978453236809756625422003644876202659392539866932715171552536928) (61270254043594882490179541446409250735348051390328351401934357497933680766265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61270254043594882490179541446409250735348051390328351401934357497933680766265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61270254043594882490179541446409250735348051390328351401934357497933680766265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12280942990022978453236809756625422003644876202659392539866932715171552536928 : Int) * 61270254043594882490179541446409250735348051390328351401934357497933680766265 = (12280942990022978453236809756625422003644876202659392539866932715171552536928 : Int) * 61270254043594882490179541446409250735348051390328351401934357497933680766265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH3)) = q11EdgeS005G038082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 2 3 q11EdgeS005G038082P01LogH3 q11EdgeS005G038082P01LogH2 q11EdgeS005G038082P01LogH3_exact hBridge32
theorem q11EdgeS005G038082P01LogH1_exact : hsum (q11EdgeS005G038082P01LogY ^ 2) 1 5 = q11EdgeS005G038082P01LogH1 := by
  have hBridge1 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge8 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P01LogH1 = N3.frac (332643489936045653614449950888496371376203197490312127237435011064995978963948916955873082054421044929) (996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555) := by simp only [q11EdgeS005G038082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P01LogH2 = N3.frac (12280942990022978453236809756625422003644876202659392539866932715171552536928) (61270254043594882490179541446409250735348051390328351401934357497933680766265) := by simp only [q11EdgeS005G038082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61270254043594882490179541446409250735348051390328351401934357497933680766265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (332031533756029950084292406999928211675104282221672147890571338498357392688303901112009296170848161185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16609912895474337942441 : Int) * (12280942990022978453236809756625422003644876202659392539866932715171552536928 : Int) * (332031533756029950084292406999928211675104282221672147890571338498357392688303901112009296170848161185 : Int) = (203985393338567843385847962856053233699638422879993115621224188879528758548338614621261961190961248 : Int) * 5419131011269898937404329 * 61270254043594882490179541446409250735348051390328351401934357497933680766265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH2) = N3.frac (203985393338567843385847962856053233699638422879993115621224188879528758548338614621261961190961248) (332031533756029950084292406999928211675104282221672147890571338498357392688303901112009296170848161185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (332031533756029950084292406999928211675104282221672147890571338498357392688303901112009296170848161185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 332031533756029950084292406999928211675104282221672147890571338498357392688303901112009296170848161185 + (203985393338567843385847962856053233699638422879993115621224188879528758548338614621261961190961248 : Int) * 3) * (996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555 : Int) = (332643489936045653614449950888496371376203197490312127237435011064995978963948916955873082054421044929 : Int) * 3 * 332031533756029950084292406999928211675104282221672147890571338498357392688303901112009296170848161185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH2)) = N3.frac (332643489936045653614449950888496371376203197490312127237435011064995978963948916955873082054421044929) (996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (332643489936045653614449950888496371376203197490312127237435011064995978963948916955873082054421044929 : Int) * 996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555 = (332643489936045653614449950888496371376203197490312127237435011064995978963948916955873082054421044929 : Int) * 996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH2)) = q11EdgeS005G038082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 1 4 q11EdgeS005G038082P01LogH2 q11EdgeS005G038082P01LogH1 q11EdgeS005G038082P01LogH2_exact hBridge32
theorem q11EdgeS005G038082P01LogH0_exact : hsum (q11EdgeS005G038082P01LogY ^ 2) 0 6 = q11EdgeS005G038082P01LogH0 := by
  have hBridge1 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge8 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P01LogH0 = N3.frac (1801164107761171606510673796639636618653244630235238271900275336150964400116358139470282882371008546260260371405063730201080428) (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865) := by simp only [q11EdgeS005G038082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P01LogH1 = N3.frac (332643489936045653614449950888496371376203197490312127237435011064995978963948916955873082054421044929) (996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555) := by simp only [q11EdgeS005G038082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16609912895474337942441 : Int) * (332643489936045653614449950888496371376203197490312127237435011064995978963948916955873082054421044929 : Int) * (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 : Int) = (1841726464361437618620670994536757256830909751583149957341410782159206370245156705548779499928066806952667566364703692310563 : Int) * 5419131011269898937404329 * 996094601268089850252877220999784635025312846665016443671714015495072178064911703336027888512544483555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH1) = N3.frac (1841726464361437618620670994536757256830909751583149957341410782159206370245156705548779499928066806952667566364703692310563) (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 + (1841726464361437618620670994536757256830909751583149957341410782159206370245156705548779499928066806952667566364703692310563 : Int) * 1) * (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 : Int) = (1801164107761171606510673796639636618653244630235238271900275336150964400116358139470282882371008546260260371405063730201080428 : Int) * 1 * 1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH1)) = N3.frac (1801164107761171606510673796639636618653244630235238271900275336150964400116358139470282882371008546260260371405063730201080428) (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1801164107761171606510673796639636618653244630235238271900275336150964400116358139470282882371008546260260371405063730201080428 : Int) * 1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 = (1801164107761171606510673796639636618653244630235238271900275336150964400116358139470282882371008546260260371405063730201080428 : Int) * 1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P01LogY ^ 2) * q11EdgeS005G038082P01LogH1)) = q11EdgeS005G038082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 0 5 q11EdgeS005G038082P01LogH1 q11EdgeS005G038082P01LogH0 q11EdgeS005G038082P01LogH1_exact hBridge32
theorem q11EdgeS005G038082P01LogP0_exact : (q11EdgeS005G038082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P01LogP0 := by
  have hBridge1 : q11EdgeS005G038082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P01LogP1_exact : (q11EdgeS005G038082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P01LogP1 := by
  have hBridge1 : q11EdgeS005G038082P01LogP1 = N3.frac (16609912895474337942441) (5419131011269898937404329) := by simp only [q11EdgeS005G038082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge10 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16609912895474337942441 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 1 * 5419131011269898937404329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P01LogP0 * (q11EdgeS005G038082P01LogY ^ 2)) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16609912895474337942441 : Int) * 5419131011269898937404329 = (16609912895474337942441 : Int) * 5419131011269898937404329 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P01LogP0 * (q11EdgeS005G038082P01LogY ^ 2)) = q11EdgeS005G038082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 0 q11EdgeS005G038082P01LogP0 q11EdgeS005G038082P01LogP1 q11EdgeS005G038082P01LogP0_exact hBridge19
theorem q11EdgeS005G038082P01LogP2_exact : (q11EdgeS005G038082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P01LogP2 := by
  have hBridge1 : q11EdgeS005G038082P01LogP2 = N3.frac (275889206395244704838702063837029161429038481) (29366980917307117524120339695505223903760027940241) := by simp only [q11EdgeS005G038082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P01LogP1 = N3.frac (16609912895474337942441) (5419131011269898937404329) := by simp only [q11EdgeS005G038082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge10 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge9.trans hBridge8
  have hInt11 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29366980917307117524120339695505223903760027940241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16609912895474337942441 : Int) * (16609912895474337942441 : Int) * (29366980917307117524120339695505223903760027940241 : Int) = (275889206395244704838702063837029161429038481 : Int) * 5419131011269898937404329 * 5419131011269898937404329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P01LogP1 * (q11EdgeS005G038082P01LogY ^ 2)) = N3.frac (275889206395244704838702063837029161429038481) (29366980917307117524120339695505223903760027940241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29366980917307117524120339695505223903760027940241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29366980917307117524120339695505223903760027940241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (275889206395244704838702063837029161429038481 : Int) * 29366980917307117524120339695505223903760027940241 = (275889206395244704838702063837029161429038481 : Int) * 29366980917307117524120339695505223903760027940241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P01LogP1 * (q11EdgeS005G038082P01LogY ^ 2)) = q11EdgeS005G038082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 1 q11EdgeS005G038082P01LogP1 q11EdgeS005G038082P01LogP2 q11EdgeS005G038082P01LogP1_exact hBridge19
theorem q11EdgeS005G038082P01LogP3_exact : (q11EdgeS005G038082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P01LogP3 := by
  have hBridge1 : q11EdgeS005G038082P01LogP3 = N3.frac (4582495687026556208084027057089674140656699538991478247306552072121) (159143516996350344130336471289374677234670263351502211433595733760866703289) := by simp only [q11EdgeS005G038082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P01LogP2 = N3.frac (275889206395244704838702063837029161429038481) (29366980917307117524120339695505223903760027940241) := by simp only [q11EdgeS005G038082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge10 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge9.trans hBridge8
  have hInt11 : (29366980917307117524120339695505223903760027940241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (159143516996350344130336471289374677234670263351502211433595733760866703289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (275889206395244704838702063837029161429038481 : Int) * (16609912895474337942441 : Int) * (159143516996350344130336471289374677234670263351502211433595733760866703289 : Int) = (4582495687026556208084027057089674140656699538991478247306552072121 : Int) * 29366980917307117524120339695505223903760027940241 * 5419131011269898937404329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P01LogP2 * (q11EdgeS005G038082P01LogY ^ 2)) = N3.frac (4582495687026556208084027057089674140656699538991478247306552072121) (159143516996350344130336471289374677234670263351502211433595733760866703289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159143516996350344130336471289374677234670263351502211433595733760866703289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (159143516996350344130336471289374677234670263351502211433595733760866703289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4582495687026556208084027057089674140656699538991478247306552072121 : Int) * 159143516996350344130336471289374677234670263351502211433595733760866703289 = (4582495687026556208084027057089674140656699538991478247306552072121 : Int) * 159143516996350344130336471289374677234670263351502211433595733760866703289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P01LogP2 * (q11EdgeS005G038082P01LogY ^ 2)) = q11EdgeS005G038082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 2 q11EdgeS005G038082P01LogP2 q11EdgeS005G038082P01LogP3 q11EdgeS005G038082P01LogP2_exact hBridge19
theorem q11EdgeS005G038082P01LogP4_exact : (q11EdgeS005G038082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P01LogP4 := by
  have hBridge1 : q11EdgeS005G038082P01LogP4 = N3.frac (76114854205397931743526117628151292125339045914341373518916269324771966760362900178787361) (862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081) := by simp only [q11EdgeS005G038082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P01LogP3 = N3.frac (4582495687026556208084027057089674140656699538991478247306552072121) (159143516996350344130336471289374677234670263351502211433595733760866703289) := by simp only [q11EdgeS005G038082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge10 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge9.trans hBridge8
  have hInt11 : (159143516996350344130336471289374677234670263351502211433595733760866703289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4582495687026556208084027057089674140656699538991478247306552072121 : Int) * (16609912895474337942441 : Int) * (862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081 : Int) = (76114854205397931743526117628151292125339045914341373518916269324771966760362900178787361 : Int) * 159143516996350344130336471289374677234670263351502211433595733760866703289 * 5419131011269898937404329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P01LogP3 * (q11EdgeS005G038082P01LogY ^ 2)) = N3.frac (76114854205397931743526117628151292125339045914341373518916269324771966760362900178787361) (862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76114854205397931743526117628151292125339045914341373518916269324771966760362900178787361 : Int) * 862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081 = (76114854205397931743526117628151292125339045914341373518916269324771966760362900178787361 : Int) * 862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P01LogP3 * (q11EdgeS005G038082P01LogY ^ 2)) = q11EdgeS005G038082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 3 q11EdgeS005G038082P01LogP3 q11EdgeS005G038082P01LogP4 q11EdgeS005G038082P01LogP3_exact hBridge19
theorem q11EdgeS005G038082P01LogP5_exact : (q11EdgeS005G038082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P01LogP5 := by
  have hBridge1 : q11EdgeS005G038082P01LogP5 = N3.frac (1264261098403388248406109444899978100441463198025004694362385582931463420611135249663865375522197562851196288201) (4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649) := by simp only [q11EdgeS005G038082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P01LogP4 = N3.frac (76114854205397931743526117628151292125339045914341373518916269324771966760362900178787361) (862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081) := by simp only [q11EdgeS005G038082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge10 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge9.trans hBridge8
  have hInt11 : (862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76114854205397931743526117628151292125339045914341373518916269324771966760362900178787361 : Int) * (16609912895474337942441 : Int) * (4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649 : Int) = (1264261098403388248406109444899978100441463198025004694362385582931463420611135249663865375522197562851196288201 : Int) * 862419568197480389829330927272540809545725408367979604910574905190538682307282860031192977067138081 * 5419131011269898937404329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P01LogP4 * (q11EdgeS005G038082P01LogY ^ 2)) = N3.frac (1264261098403388248406109444899978100441463198025004694362385582931463420611135249663865375522197562851196288201) (4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1264261098403388248406109444899978100441463198025004694362385582931463420611135249663865375522197562851196288201 : Int) * 4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649 = (1264261098403388248406109444899978100441463198025004694362385582931463420611135249663865375522197562851196288201 : Int) * 4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P01LogP4 * (q11EdgeS005G038082P01LogY ^ 2)) = q11EdgeS005G038082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 4 q11EdgeS005G038082P01LogP4 q11EdgeS005G038082P01LogP5 q11EdgeS005G038082P01LogP4_exact hBridge19
theorem q11EdgeS005G038082P01LogP6_exact : (q11EdgeS005G038082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P01LogP6 := by
  have hBridge1 : q11EdgeS005G038082P01LogP6 = N3.frac (20999266721616989387016962277597271187607977038752827292439926558488626221061696892034623561528891397031679191451467476695678785438641) (25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521) := by simp only [q11EdgeS005G038082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P01LogP5 = N3.frac (1264261098403388248406109444899978100441463198025004694362385582931463420611135249663865375522197562851196288201) (4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649) := by simp only [q11EdgeS005G038082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge10 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge9.trans hBridge8
  have hInt11 : (4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1264261098403388248406109444899978100441463198025004694362385582931463420611135249663865375522197562851196288201 : Int) * (16609912895474337942441 : Int) * (25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521 : Int) = (20999266721616989387016962277597271187607977038752827292439926558488626221061696892034623561528891397031679191451467476695678785438641 : Int) * 4673564626744961477641696430247012627003672001256247069981646559399494009730163591596711955509299946631968061918698770152649 * 5419131011269898937404329 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P01LogP5 * (q11EdgeS005G038082P01LogY ^ 2)) = N3.frac (20999266721616989387016962277597271187607977038752827292439926558488626221061696892034623561528891397031679191451467476695678785438641) (25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20999266721616989387016962277597271187607977038752827292439926558488626221061696892034623561528891397031679191451467476695678785438641 : Int) * 25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521 = (20999266721616989387016962277597271187607977038752827292439926558488626221061696892034623561528891397031679191451467476695678785438641 : Int) * 25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P01LogP5 * (q11EdgeS005G038082P01LogY ^ 2)) = q11EdgeS005G038082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01LogY ^ 2) 5 q11EdgeS005G038082P01LogP5 q11EdgeS005G038082P01LogP6 q11EdgeS005G038082P01LogP5_exact hBridge19
def q11EdgeS005G038082P01LogPositive : QI := ⟨((-1402377845635 : Rat) / 1099511627776), ((-1402377845633 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P01LogPositive_exact : logPos q11EdgeS005G038082P01LogArgument q11EdgeS005G038082P01LogK = q11EdgeS005G038082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P01LogArgument q11EdgeS005G038082P01LogK q11EdgeS005G038082P01LogDown q11EdgeS005G038082P01LogUp q11EdgeS005G038082P01LogY q11EdgeS005G038082P01LogH0 q11EdgeS005G038082P01LogP6 q11EdgeS005G038082P01LogPositive
    q11EdgeS005G038082P01LogDown_exact q11EdgeS005G038082P01LogUp_exact q11EdgeS005G038082P01LogY_exact q11EdgeS005G038082P01LogH0_exact q11EdgeS005G038082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P01LogDown = N3.frac (1228391078797) (1099511627776) := by simp only [q11EdgeS005G038082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P01LogUp = N3.frac (614195539399) (549755813888) := by simp only [q11EdgeS005G038082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P01LogY = N3.frac (128879451021) (2327902706573) := by simp only [q11EdgeS005G038082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P01LogH0 = N3.frac (1801164107761171606510673796639636618653244630235238271900275336150964400116358139470282882371008546260260371405063730201080428) (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865) := by simp only [q11EdgeS005G038082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P01LogP6 = N3.frac (20999266721616989387016962277597271187607977038752827292439926558488626221061696892034623561528891397031679191451467476695678785438641) (25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521) := by simp only [q11EdgeS005G038082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1228391078797 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2327902706573 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2327902706573 ≤ (128879451021 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G038082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (128879451021 : Int) * (1801164107761171606510673796639636618653244630235238271900275336150964400116358139470282882371008546260260371405063730201080428 : Int) * (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 : Int) = (232133041406989082026868268287726161980958896305133646571636215781882527066710825536755009623549100288121639255206179967833703501707716988 : Int) * 2327902706573 * 1799322381296810168892053125645099861396413720483655121942933925368805193746112982764734102871080479453307703838699026508769865 := by decide +kernel
  have hBridge21 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0) = N3.frac (232133041406989082026868268287726161980958896305133646571636215781882527066710825536755009623549100288121639255206179967833703501707716988) (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (232133041406989082026868268287726161980958896305133646571636215781882527066710825536755009623549100288121639255206179967833703501707716988 : Int) * (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 : Int) = (464266082813978164053736536575452323961917792610267293143272431563765054133421651073510019247098200576243278510412359935667407003415433976 : Int) * 1 * 4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) = N3.frac (464266082813978164053736536575452323961917792610267293143272431563765054133421651073510019247098200576243278510412359935667407003415433976) (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (58957998039131929365248797385468846888579262168240747869650191879021356283472629455950676900805701843569049786187431675068451668927301492124831827845520350065533 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (128879451021 : Int) * (20999266721616989387016962277597271187607977038752827292439926558488626221061696892034623561528891397031679191451467476695678785438641 : Int) * (58957998039131929365248797385468846888579262168240747869650191879021356283472629455950676900805701843569049786187431675068451668927301492124831827845520350065533 : Int) = (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461 : Int) * 2327902706573 * 25326659001967650858137424856688191179797927784279372391114919516276599663287705224604357587403141644007801425774433314353345392693071847871163417521 := by decide +kernel
  have hBridge31 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) = N3.frac (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461) (58957998039131929365248797385468846888579262168240747869650191879021356283472629455950676900805701843569049786187431675068451668927301492124831827845520350065533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2327902706573 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (128879451021 : Int) * (128879451021 : Int) * (5419131011269898937404329 : Int) = (16609912895474337942441 : Int) * 2327902706573 * 2327902706573 := by decide +kernel
  have hBridge36 : (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) = N3.frac (16609912895474337942441) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G038082P01LogY ^ 2) = (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogY) := pow_two q11EdgeS005G038082P01LogY
  have hBridge38 : (q11EdgeS005G038082P01LogY ^ 2) = N3.frac (16609912895474337942441) (5419131011269898937404329) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5419131011269898937404329 - (16609912895474337942441 : Int) * 1) * (5419131011269898937404329 : Int) = (5402521098374424599461888 : Int) * 1 * 5419131011269898937404329 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2)) = N3.frac (5402521098374424599461888) (5419131011269898937404329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (58957998039131929365248797385468846888579262168240747869650191879021356283472629455950676900805701843569049786187431675068451668927301492124831827845520350065533 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5419131011269898937404329 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (58777288768607752528078619076827292469204795446950490179725190514991332106517993785277665399709824729805056203191184337557173632415653437041572081490475956043776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5402521098374424599461888 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461 : Int) * 5419131011269898937404329 * (58777288768607752528078619076827292469204795446950490179725190514991332106517993785277665399709824729805056203191184337557173632415653437041572081490475956043776 : Int) = (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461 : Int) * 58957998039131929365248797385468846888579262168240747869650191879021356283472629455950676900805701843569049786187431675068451668927301492124831827845520350065533 * (5402521098374424599461888 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))) = N3.frac (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461) (58777288768607752528078619076827292469204795446950490179725190514991332106517993785277665399709824729805056203191184337557173632415653437041572081490475956043776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (58777288768607752528078619076827292469204795446950490179725190514991332106517993785277665399709824729805056203191184337557173632415653437041572081490475956043776 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461 : Int) * (29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888 : Int) = (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461 : Int) * 1 * 58777288768607752528078619076827292469204795446950490179725190514991332106517993785277665399709824729805056203191184337557173632415653437041572081490475956043776 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2)))) = N3.frac (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461) (29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge60 : (q11EdgeS005G038082P01LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS005G038082P01LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS005G038082P01LogK : Rat) = N3.frac (-2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-2 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G038082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((614195539399 : Int) * 1099511627776 - (1228391078797 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G038082P01LogUp - q11EdgeS005G038082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1228391078797 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1228391078797 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1228391078797 : Int) = (1 : Int) * 1099511627776 * (1228391078797 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G038082P01LogUp - q11EdgeS005G038082P01LogDown) / q11EdgeS005G038082P01LogDown) = N3.frac (1) (1228391078797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((464266082813978164053736536575452323961917792610267293143272431563765054133421651073510019247098200576243278510412359935667407003415433976 : Int) * 29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888 - (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461 : Int) * 4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645) * (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) = (1254103653831081399402512905018314690418558113639874342370473531885593878156980018889220103195310397762740196903183577825002895911639503312928308354515369079705859 : Int) * 4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 * 29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) = N3.frac (1254103653831081399402512905018314690418558113639874342370473531885593878156980018889220103195310397762740196903183577825002895911639503312928308354515369079705859) (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G038082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1254103653831081399402512905018314690418558113639874342370473531885593878156980018889220103195310397762740196903183577825002895911639503312928308354515369079705859 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880) * (1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 : Int) = (-1376276155726664246124689433852848002147475545702894123986086989349514877091968294789918669928771112225449871206032983393912614184060962409723901572985086431838395395259865283693 : Int) * 11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) + ((q11EdgeS005G038082P01LogK : Rat) * L2.hi)) = N3.frac (-1376276155726664246124689433852848002147475545702894123986086989349514877091968294789918669928771112225449871206032983393912614184060962409723901572985086431838395395259865283693) (1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((464266082813978164053736536575452323961917792610267293143272431563765054133421651073510019247098200576243278510412359935667407003415433976 : Int) * 29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888 + (2706373966925552025625529403151802117586576778914837623961283558479571994842897283216124192334235338680172563140054284561375192950288100760302461 : Int) * 4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645) * (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) = (1254103653831083483310467437693374422076198540527504884034593296310564328345320048159656132226218474178368294264394361557876513753438615571826880076352954512600829 : Int) * 4188647441418219905815199719860132403979578659189573448978850247318544797744756065576278618568263258208261519143499365628905643654279822645 * 29388644384303876264039309538413646234602397723475245089862595257495666053258996892638832699854912364902528101595592168778586816207826718520786040745237978021888 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) = N3.frac (1254103653831083483310467437693374422076198540527504884034593296310564328345320048159656132226218474178368294264394361557876513753438615571826880076352954512600829) (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1228391078797 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1254103653831083483310467437693374422076198540527504884034593296310564328345320048159656132226218474178368294264394361557876513753438615571826880076352954512600829 : Int) * 1228391078797 + (1 : Int) * 11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880) * (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) = (1254103653840294416443454486834628813380650447276597825138249615198272020586172354899175959097078121185157285771606079590125656899101538432250540501923747584175869 : Int) * 11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 * 1228391078797 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) + ((q11EdgeS005G038082P01LogUp - q11EdgeS005G038082P01LogDown) / q11EdgeS005G038082P01LogDown)) = N3.frac (1254103653840294416443454486834628813380650447276597825138249615198272020586172354899175959097078121185157285771606079590125656899101538432250540501923747584175869) (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G038082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1254103653840294416443454486834628813380650447276597825138249615198272020586172354899175959097078121185157285771606079590125656899101538432250540501923747584175869 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880) * (1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 : Int) = (-1376276155725785624349675430290661941462756211865260801235192449558431152006863682977496154177621252698839593071943438688893835609528392420587993065076417429521823658793091941267 : Int) * 11314628087956992361655134172289253800321923123537969359597099174135831430504713803665950589444141260487473319114302984979755924240013286630502625686916621538426880 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) + ((q11EdgeS005G038082P01LogUp - q11EdgeS005G038082P01LogDown) / q11EdgeS005G038082P01LogDown)) + ((q11EdgeS005G038082P01LogK : Rat) * L2.lo)) = N3.frac (-1376276155725785624349675430290661941462756211865260801235192449558431152006863682977496154177621252698839593071943438688893835609528392420587993065076417429521823658793091941267) (1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-1402377845635 : Int) * 1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 ≤ (-1376276155726664246124689433852848002147475545702894123986086989349514877091968294789918669928771112225449871206032983393912614184060962409723901572985086431838395395259865283693 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-1376276155726664246124689433852848002147475545702894123986086989349514877091968294789918669928771112225449871206032983393912614184060962409723901572985086431838395395259865283693 : Int) * 1099511627776 < ((-1402377845635 : Int)+1) * 1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) + ((q11EdgeS005G038082P01LogK : Rat) * L2.hi))) = N3.frac (-1402377845635) 1099511627776 := root129_rdn_cert (-1402377845635 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-1402377845633 : Int)-1) * 1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 < (-1376276155725785624349675430290661941462756211865260801235192449558431152006863682977496154177621252698839593071943438688893835609528392420587993065076417429521823658793091941267 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-1376276155725785624349675430290661941462756211865260801235192449558431152006863682977496154177621252698839593071943438688893835609528392420587993065076417429521823658793091941267 : Int) * 1099511627776 ≤ (-1402377845633 : Int) * 1079047020717334018865121285656857852966491997102543769798002164281447547007056599012942370361723066376445133124761866090751259254456833518076193398181593088000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) + ((q11EdgeS005G038082P01LogUp - q11EdgeS005G038082P01LogDown) / q11EdgeS005G038082P01LogDown)) + ((q11EdgeS005G038082P01LogK : Rat) * L2.lo))) = N3.frac (-1402377845633) 1099511627776 := root129_rup_cert (-1402377845633 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G038082P01LogPositive.lo = N3.frac (-1402377845635) (1099511627776) := by simp only [q11EdgeS005G038082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G038082P01LogPositive.hi = N3.frac (-1402377845633) (1099511627776) := by simp only [q11EdgeS005G038082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-1402377845635 : Int) * 1099511627776 = (-1402377845635 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) + ((q11EdgeS005G038082P01LogK : Rat) * L2.hi))) = q11EdgeS005G038082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-1402377845633 : Int) * 1099511627776 = (-1402377845633 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P01LogY * q11EdgeS005G038082P01LogP6) / ((1 : Rat) - (q11EdgeS005G038082P01LogY ^ 2))))) + ((q11EdgeS005G038082P01LogUp - q11EdgeS005G038082P01LogDown) / q11EdgeS005G038082P01LogDown)) + ((q11EdgeS005G038082P01LogK : Rat) * L2.lo))) = q11EdgeS005G038082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G038082P01LogValue : QI := ⟨((-1402377845635 : Rat) / 1099511627776), ((-1402377845633 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G038082P01LogValue_exact : logI q11EdgeS005G038082P01LogArgument = q11EdgeS005G038082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P01LogArgument q11EdgeS005G038082P01LogK q11EdgeS005G038082P01LogPositive q11EdgeS005G038082P01LogValue q11EdgeS005G038082P01LogK_exact q11EdgeS005G038082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P01LogArgument = N3.frac (59443539853583999912570373740689149943985944049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (212827541304434848421565558321339993439506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 212827541304434848421565558321339993439506250000 < (59443539853583999912570373740689149943985944049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P01LogPositive.lo = N3.frac (-1402377845635) (1099511627776) := by simp only [q11EdgeS005G038082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P01LogPositive.hi = N3.frac (-1402377845633) (1099511627776) := by simp only [q11EdgeS005G038082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P01LogValue.lo = N3.frac (-1402377845635) (1099511627776) := by simp only [q11EdgeS005G038082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P01LogValue.hi = N3.frac (-1402377845633) (1099511627776) := by simp only [q11EdgeS005G038082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-1402377845635 : Int) * 1099511627776 = (-1402377845635 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P01LogPositive.lo = q11EdgeS005G038082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-1402377845633 : Int) * 1099511627776 = (-1402377845633 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P01LogPositive.hi = q11EdgeS005G038082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P01AtanMagnitude : Rat := ((240693877581078249527257 : Rat) / 38858681765712500000000)
def q11EdgeS005G038082P01AtanReduced : Rat := ((38858681765712500000000 : Rat) / 240693877581078249527257)
def q11EdgeS005G038082P01AtanRatio : Rat := ((-85259150518228249527257 : Rat) / 1001634192090025498109028)
def q11EdgeS005G038082P01AtanDown : Rat := ((-93590482543 : Rat) / 1099511627776)
def q11EdgeS005G038082P01AtanUp : Rat := ((-46795241271 : Rat) / 549755813888)
def q11EdgeS005G038082P01AtanIndex : Nat := 1
theorem q11EdgeS005G038082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P01AtanArgument = q11EdgeS005G038082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P01AtanArgument = N3.frac (-240693877581078249527257) (38858681765712500000000) := by simp only [q11EdgeS005G038082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (38858681765712500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-240693877581078249527257 : Int) * 1 < (0 : Int) * 38858681765712500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P01AtanArgument) = N3.frac (240693877581078249527257) (38858681765712500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-240693877581078249527257) (38858681765712500000000))
  have hBridge8 : q11EdgeS005G038082P01AtanMagnitude = N3.frac (240693877581078249527257) (38858681765712500000000) := by simp only [q11EdgeS005G038082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (240693877581078249527257 : Int) * 38858681765712500000000 = (240693877581078249527257 : Int) * 38858681765712500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P01AtanArgument) = q11EdgeS005G038082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P01AtanMagnitude = q11EdgeS005G038082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P01AtanMagnitude = N3.frac (240693877581078249527257) (38858681765712500000000) := by simp only [q11EdgeS005G038082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (38858681765712500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 38858681765712500000000 < (240693877581078249527257 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 38858681765712500000000 * (240693877581078249527257 : Int) = (38858681765712500000000 : Int) * 1 * (240693877581078249527257 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P01AtanMagnitude) = N3.frac (38858681765712500000000) (240693877581078249527257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P01AtanReduced = N3.frac (38858681765712500000000) (240693877581078249527257) := by simp only [q11EdgeS005G038082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (38858681765712500000000 : Int) * 240693877581078249527257 = (38858681765712500000000 : Int) * 240693877581078249527257 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P01AtanMagnitude) = q11EdgeS005G038082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P01AtanIndex_exact : atIdx q11EdgeS005G038082P01AtanReduced = q11EdgeS005G038082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P01AtanReduced = N3.frac (38858681765712500000000) (240693877581078249527257) := by simp only [q11EdgeS005G038082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (240693877581078249527257 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 240693877581078249527257 ≤ (38858681765712500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G038082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (240693877581078249527257 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (38858681765712500000000 : Int) * 8 < (3 : Int) * 240693877581078249527257 := by decide +kernel
  have hBridge25 : q11EdgeS005G038082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G038082P01AtanIndex]
theorem q11EdgeS005G038082P01AtanRatio_exact : (q11EdgeS005G038082P01AtanReduced - (q11EdgeS005G038082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P01AtanReduced * ((q11EdgeS005G038082P01AtanIndex : Rat) / 4)) = q11EdgeS005G038082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P01AtanReduced = N3.frac (38858681765712500000000) (240693877581078249527257) := by simp only [q11EdgeS005G038082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G038082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G038082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G038082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (962775510324312998109028 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((38858681765712500000000 : Int) * 4 - (1 : Int) * 240693877581078249527257) * (962775510324312998109028 : Int) = (-85259150518228249527257 : Int) * 240693877581078249527257 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P01AtanReduced - ((q11EdgeS005G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-85259150518228249527257) (962775510324312998109028) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38858681765712500000000 : Int) * (1 : Int) * (240693877581078249527257 : Int) = (9714670441428125000000 : Int) * 240693877581078249527257 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P01AtanReduced * ((q11EdgeS005G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (9714670441428125000000) (240693877581078249527257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 240693877581078249527257 + (9714670441428125000000 : Int) * 1) * (240693877581078249527257 : Int) = (250408548022506374527257 : Int) * 1 * 240693877581078249527257 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P01AtanReduced * ((q11EdgeS005G038082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (250408548022506374527257) (240693877581078249527257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962775510324312998109028 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (240693877581078249527257 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1001634192090025498109028 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (250408548022506374527257 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-85259150518228249527257 : Int) * 240693877581078249527257 * (1001634192090025498109028 : Int) = (-85259150518228249527257 : Int) * 962775510324312998109028 * (250408548022506374527257 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P01AtanReduced - ((q11EdgeS005G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P01AtanReduced * ((q11EdgeS005G038082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-85259150518228249527257) (1001634192090025498109028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P01AtanRatio = N3.frac (-85259150518228249527257) (1001634192090025498109028) := by simp only [q11EdgeS005G038082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1001634192090025498109028 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1001634192090025498109028 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-85259150518228249527257 : Int) * 1001634192090025498109028 = (-85259150518228249527257 : Int) * 1001634192090025498109028 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P01AtanReduced - ((q11EdgeS005G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P01AtanReduced * ((q11EdgeS005G038082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P01AtanDown_exact : rdn q11EdgeS005G038082P01AtanRatio = q11EdgeS005G038082P01AtanDown := by
  have hBridge1 : q11EdgeS005G038082P01AtanRatio = N3.frac (-85259150518228249527257) (1001634192090025498109028) := by simp only [q11EdgeS005G038082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1001634192090025498109028 : Nat) := by decide +kernel
  have hInt3 : (-93590482543 : Int) * 1001634192090025498109028 ≤ (-85259150518228249527257 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-85259150518228249527257 : Int) * 1099511627776 < ((-93590482543 : Int)+1) * 1001634192090025498109028 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P01AtanRatio) = N3.frac (-93590482543) 1099511627776 := root129_rdn_cert (-93590482543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-93590482543 : Int) * 1099511627776 = (-93590482543 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P01AtanRatio) = q11EdgeS005G038082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P01AtanUp_exact : rup q11EdgeS005G038082P01AtanRatio = q11EdgeS005G038082P01AtanUp := by
  have hBridge1 : q11EdgeS005G038082P01AtanRatio = N3.frac (-85259150518228249527257) (1001634192090025498109028) := by simp only [q11EdgeS005G038082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1001634192090025498109028 : Nat) := by decide +kernel
  have hInt3 : ((-93590482542 : Int)-1) * 1001634192090025498109028 < (-85259150518228249527257 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-85259150518228249527257 : Int) * 1099511627776 ≤ (-93590482542 : Int) * 1001634192090025498109028 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P01AtanRatio) = N3.frac (-93590482542) 1099511627776 := root129_rup_cert (-93590482542 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P01AtanUp = N3.frac (-46795241271) (549755813888) := by simp only [q11EdgeS005G038082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-93590482542 : Int) * 549755813888 = (-46795241271 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P01AtanRatio) = q11EdgeS005G038082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P01AtanH0 : Rat := ((8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G038082P01AtanH1 : Rat := ((2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G038082P01AtanH2 : Rat := ((1218123744942322616391219153787315577483303422765298017104795740357091586213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G038082P01AtanH3 : Rat := ((143878127492340415718210883116113558402846163133439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G038082P01AtanH4 : Rat := ((13219351409957236632046295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G038082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P01AtanP1 : Rat := ((8759178422631587746849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082P01AtanP2 : Rat := ((76723206639494789611997621666525796509428801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082P01AtanP3 : Rat := ((672032256111767331363308071203469305298059445527657227407577598049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082P01AtanP4 : Rat := ((5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082P01AtanP5 : Rat := ((51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082P01AtanP6 : Rat := ((451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082P01AtanH6_exact : hsum (-q11EdgeS005G038082P01AtanDown ^ 2) 6 0 = q11EdgeS005G038082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge8 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (-8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P01AtanH5_exact : hsum (-q11EdgeS005G038082P01AtanDown ^ 2) 5 1 = q11EdgeS005G038082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge8 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (-8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-8759178422631587746849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH6)) = q11EdgeS005G038082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P01AtanDown ^ 2) 5 0 q11EdgeS005G038082P01AtanH6 q11EdgeS005G038082P01AtanH5 q11EdgeS005G038082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_20d05c1e3399c665 : q11EdgeS005G038082P01AtanH4 = N3.frac (13219351409957236632046295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanH4_exact : hsum (-q11EdgeS005G038082P01AtanDown ^ 2) 4 2 = q11EdgeS005G038082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge8 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (-8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P01AtanH4 = N3.frac (13219351409957236632046295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20d05c1e3399c665
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8759178422631587746849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8759178422631587746849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH5) = N3.frac (-8759178422631587746849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8759178422631587746849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13219351409957236632046295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH5)) = N3.frac (13219351409957236632046295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13219351409957236632046295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13219351409957236632046295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH5)) = q11EdgeS005G038082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P01AtanDown ^ 2) 4 1 q11EdgeS005G038082P01AtanH5 q11EdgeS005G038082P01AtanH4 q11EdgeS005G038082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2fc8d648535c44ef : q11EdgeS005G038082P01AtanH3 = N3.frac (143878127492340415718210883116113558402846163133439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanH3_exact : hsum (-q11EdgeS005G038082P01AtanDown ^ 2) 3 3 = q11EdgeS005G038082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge8 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (-8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P01AtanH3 = N3.frac (143878127492340415718210883116113558402846163133439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2fc8d648535c44ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P01AtanH4 = N3.frac (13219351409957236632046295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20d05c1e3399c665
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8759178422631587746849 : Int) * (13219351409957236632046295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-115790657631281883421987903256922934727308374455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH4) = N3.frac (-115790657631281883421987903256922934727308374455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-115790657631281883421987903256922934727308374455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143878127492340415718210883116113558402846163133439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH4)) = N3.frac (143878127492340415718210883116113558402846163133439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143878127492340415718210883116113558402846163133439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143878127492340415718210883116113558402846163133439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH4)) = q11EdgeS005G038082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P01AtanDown ^ 2) 3 2 q11EdgeS005G038082P01AtanH4 q11EdgeS005G038082P01AtanH3 q11EdgeS005G038082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41d112cc472b9ba3 : q11EdgeS005G038082P01AtanH2 = N3.frac (1218123744942322616391219153787315577483303422765298017104795740357091586213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanH2_exact : hsum (-q11EdgeS005G038082P01AtanDown ^ 2) 2 4 = q11EdgeS005G038082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge8 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (-8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P01AtanH2 = N3.frac (1218123744942322616391219153787315577483303422765298017104795740357091586213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41d112cc472b9ba3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P01AtanH3 = N3.frac (143878127492340415718210883116113558402846163133439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2fc8d648535c44ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8759178422631587746849 : Int) * (143878127492340415718210883116113558402846163133439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1260254189819544802001202845505390797028583553901184174695471427738783711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH3) = N3.frac (-1260254189819544802001202845505390797028583553901184174695471427738783711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1260254189819544802001202845505390797028583553901184174695471427738783711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218123744942322616391219153787315577483303422765298017104795740357091586213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH3)) = N3.frac (1218123744942322616391219153787315577483303422765298017104795740357091586213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218123744942322616391219153787315577483303422765298017104795740357091586213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218123744942322616391219153787315577483303422765298017104795740357091586213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH3)) = q11EdgeS005G038082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P01AtanDown ^ 2) 2 3 q11EdgeS005G038082P01AtanH3 q11EdgeS005G038082P01AtanH2 q11EdgeS005G038082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7aad3083e2184d9 : q11EdgeS005G038082P01AtanH1 = N3.frac (2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanH1_exact : hsum (-q11EdgeS005G038082P01AtanDown ^ 2) 1 5 = q11EdgeS005G038082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge8 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (-8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P01AtanH1 = N3.frac (2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7aad3083e2184d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P01AtanH2 = N3.frac (1218123744942322616391219153787315577483303422765298017104795740357091586213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41d112cc472b9ba3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8759178422631587746849 : Int) * (1218123744942322616391219153787315577483303422765298017104795740357091586213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10669763222793975927507937822874338844444923476503340848525458029222576600599170589501004102592837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH2) = N3.frac (-10669763222793975927507937822874338844444923476503340848525458029222576600599170589501004102592837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10669763222793975927507937822874338844444923476503340848525458029222576600599170589501004102592837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH2)) = N3.frac (2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH2)) = q11EdgeS005G038082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P01AtanDown ^ 2) 1 4 q11EdgeS005G038082P01AtanH2 q11EdgeS005G038082P01AtanH1 q11EdgeS005G038082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_340a0efa0345db27 : q11EdgeS005G038082P01AtanH0 = N3.frac (8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanH0_exact : hsum (-q11EdgeS005G038082P01AtanDown ^ 2) 0 6 = q11EdgeS005G038082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge8 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (-8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P01AtanH0 = N3.frac (8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_340a0efa0345db27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P01AtanH1 = N3.frac (2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7aad3083e2184d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8759178422631587746849 : Int) * (2456395263265857169238742132802958353521678799845430608440307599005441206676040664687020206309152443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21516004387452734515826631162860081604147681852203292638218939363704082316674757339536745034663091751712717671801233902107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH1) = N3.frac (-21516004387452734515826631162860081604147681852203292638218939363704082316674757339536745034663091751712717671801233902107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21516004387452734515826631162860081604147681852203292638218939363704082316674757339536745034663091751712717671801233902107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH1)) = N3.frac (8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P01AtanDown ^ 2)) * q11EdgeS005G038082P01AtanH1)) = q11EdgeS005G038082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P01AtanDown ^ 2) 0 5 q11EdgeS005G038082P01AtanH1 q11EdgeS005G038082P01AtanH0 q11EdgeS005G038082P01AtanH1_exact hBridge33
theorem q11EdgeS005G038082P01AtanP0_exact : (q11EdgeS005G038082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7726e259f7167989 : q11EdgeS005G038082P01AtanP1 = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanP1_exact : (q11EdgeS005G038082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P01AtanP1 = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7726e259f7167989
  have hBridge2 : q11EdgeS005G038082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge10 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8759178422631587746849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P01AtanP0 * (q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8759178422631587746849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8759178422631587746849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P01AtanP0 * (q11EdgeS005G038082P01AtanDown ^ 2)) = q11EdgeS005G038082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01AtanDown ^ 2) 0 q11EdgeS005G038082P01AtanP0 q11EdgeS005G038082P01AtanP1 q11EdgeS005G038082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c51bcd4a68eceeb8 : q11EdgeS005G038082P01AtanP2 = N3.frac (76723206639494789611997621666525796509428801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanP2_exact : (q11EdgeS005G038082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P01AtanP2 = N3.frac (76723206639494789611997621666525796509428801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c51bcd4a68eceeb8
  have hBridge2 : q11EdgeS005G038082P01AtanP1 = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7726e259f7167989
  have hBridge3 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge10 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8759178422631587746849 : Int) * (8759178422631587746849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76723206639494789611997621666525796509428801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P01AtanP1 * (q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (76723206639494789611997621666525796509428801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76723206639494789611997621666525796509428801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76723206639494789611997621666525796509428801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P01AtanP1 * (q11EdgeS005G038082P01AtanDown ^ 2)) = q11EdgeS005G038082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01AtanDown ^ 2) 1 q11EdgeS005G038082P01AtanP1 q11EdgeS005G038082P01AtanP2 q11EdgeS005G038082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a6ff8b811727c224 : q11EdgeS005G038082P01AtanP3 = N3.frac (672032256111767331363308071203469305298059445527657227407577598049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanP3_exact : (q11EdgeS005G038082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P01AtanP3 = N3.frac (672032256111767331363308071203469305298059445527657227407577598049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a6ff8b811727c224
  have hBridge2 : q11EdgeS005G038082P01AtanP2 = N3.frac (76723206639494789611997621666525796509428801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c51bcd4a68eceeb8
  have hBridge3 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge10 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76723206639494789611997621666525796509428801 : Int) * (8759178422631587746849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (672032256111767331363308071203469305298059445527657227407577598049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P01AtanP2 * (q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (672032256111767331363308071203469305298059445527657227407577598049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (672032256111767331363308071203469305298059445527657227407577598049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (672032256111767331363308071203469305298059445527657227407577598049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P01AtanP2 * (q11EdgeS005G038082P01AtanDown ^ 2)) = q11EdgeS005G038082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01AtanDown ^ 2) 2 q11EdgeS005G038082P01AtanP2 q11EdgeS005G038082P01AtanP3 q11EdgeS005G038082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f9faec686ecf4751 : q11EdgeS005G038082P01AtanP4 = N3.frac (5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanP4_exact : (q11EdgeS005G038082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P01AtanP4 = N3.frac (5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9faec686ecf4751
  have hBridge2 : q11EdgeS005G038082P01AtanP3 = N3.frac (672032256111767331363308071203469305298059445527657227407577598049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a6ff8b811727c224
  have hBridge3 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge10 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (672032256111767331363308071203469305298059445527657227407577598049 : Int) * (8759178422631587746849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P01AtanP3 * (q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P01AtanP3 * (q11EdgeS005G038082P01AtanDown ^ 2)) = q11EdgeS005G038082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01AtanDown ^ 2) 3 q11EdgeS005G038082P01AtanP3 q11EdgeS005G038082P01AtanP4 q11EdgeS005G038082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4796cb137f070c78 : q11EdgeS005G038082P01AtanP5 = N3.frac (51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanP5_exact : (q11EdgeS005G038082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P01AtanP5 = N3.frac (51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4796cb137f070c78
  have hBridge2 : q11EdgeS005G038082P01AtanP4 = N3.frac (5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9faec686ecf4751
  have hBridge3 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge10 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5886450437046617367609493138154945226628547812104272254093675974293332443218895288297601 : Int) * (8759178422631587746849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P01AtanP4 * (q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P01AtanP4 * (q11EdgeS005G038082P01AtanDown ^ 2)) = q11EdgeS005G038082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01AtanDown ^ 2) 4 q11EdgeS005G038082P01AtanP4 q11EdgeS005G038082P01AtanP5 q11EdgeS005G038082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9680a54cbf572117 : q11EdgeS005G038082P01AtanP6 = N3.frac (451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanP6_exact : (q11EdgeS005G038082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P01AtanP6 = N3.frac (451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9680a54cbf572117
  have hBridge2 : q11EdgeS005G038082P01AtanP5 = N3.frac (51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4796cb137f070c78
  have hBridge3 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93590482543 : Int) * (-93590482543 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8759178422631587746849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P01AtanDown ^ 2) = (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanDown) := pow_two q11EdgeS005G038082P01AtanDown
  have hBridge10 : (q11EdgeS005G038082P01AtanDown ^ 2) = N3.frac (8759178422631587746849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51560469654069010222928098399269372446106883933712384131378433683099875460299298514750150097604366092562009249 : Int) * (8759178422631587746849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P01AtanP5 * (q11EdgeS005G038082P01AtanDown ^ 2)) = N3.frac (451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P01AtanP5 * (q11EdgeS005G038082P01AtanDown ^ 2)) = q11EdgeS005G038082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P01AtanDown ^ 2) 5 q11EdgeS005G038082P01AtanP5 q11EdgeS005G038082P01AtanP6 q11EdgeS005G038082P01AtanP5_exact hBridge19
def q11EdgeS005G038082P01AtanSeries : QI := ⟨((-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967 : Rat) / (45045 * 2 ^ 520)), ((-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G038082P01AtanShifted : QI := ⟨((2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G038082P01AtanPositive : QI := ⟨((20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G038082P01AtanValue : QI := ⟨((-775558681715 : Rat) / 549755813888), ((-387779340857 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_acf56b9f46887bb0 : q11EdgeS005G038082P01AtanSeries.lo = N3.frac (-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c7e54b54861d7e7 : q11EdgeS005G038082P01AtanSeries.hi = N3.frac (-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanSeries_exact : atser q11EdgeS005G038082P01AtanRatio = q11EdgeS005G038082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P01AtanRatio q11EdgeS005G038082P01AtanDown q11EdgeS005G038082P01AtanUp q11EdgeS005G038082P01AtanH0 q11EdgeS005G038082P01AtanP6 q11EdgeS005G038082P01AtanSeries
    q11EdgeS005G038082P01AtanDown_exact q11EdgeS005G038082P01AtanUp_exact q11EdgeS005G038082P01AtanH0_exact q11EdgeS005G038082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P01AtanDown = N3.frac (-93590482543) (1099511627776) := by simp only [q11EdgeS005G038082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P01AtanUp = N3.frac (-46795241271) (549755813888) := by simp only [q11EdgeS005G038082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P01AtanH0 = N3.frac (8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_340a0efa0345db27
  have hBridge7 : q11EdgeS005G038082P01AtanP6 = N3.frac (451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9680a54cbf572117
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-93590482543 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-93590482543 : Int) * (8925979823183685528641933299827576062948282890301056179320015731049639927971679982052184404081014494173691773213768830645733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-835386758820842947150764584995283142429365938956546582365112209887286708745269292758637517785161044974692875110825946751786997753939019 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanH0) = N3.frac (-835386758820842947150764584995283142429365938956546582365112209887286708745269292758637517785161044974692875110825946751786997753939019) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G038082P01AtanDown) = N3.frac (93590482543) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-93590482543) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (93590482543 : Int) * (451627353254672039698858893787827732562747482188882843943266951998711702133200752043939104156303656863288105123831398677392208606401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (42268021920722677764626256276069982550305090883915843234744518953424246516987140844882754296495596141070627540171491371191748788341587148557743 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G038082P01AtanDown) * q11EdgeS005G038082P01AtanP6) = N3.frac (42268021920722677764626256276069982550305090883915843234744518953424246516987140844882754296495596141070627540171491371191748788341587148557743) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (42268021920722677764626256276069982550305090883915843234744518953424246516987140844882754296495596141070627540171491371191748788341587148557743 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (42268021920722677764626256276069982550305090883915843234744518953424246516987140844882754296495596141070627540171491371191748788341587148557743 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G038082P01AtanDown) * q11EdgeS005G038082P01AtanP6) / (13 : Rat)) = N3.frac (42268021920722677764626256276069982550305090883915843234744518953424246516987140844882754296495596141070627540171491371191748788341587148557743) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-835386758820842947150764584995283142429365938956546582365112209887286708745269292758637517785161044974692875110825946751786997753939019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (42268021920722677764626256276069982550305090883915843234744518953424246516987140844882754296495596141070627540171491371191748788341587148557743 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanH0) - (((-q11EdgeS005G038082P01AtanDown) * q11EdgeS005G038082P01AtanP6) / (13 : Rat))) = N3.frac (-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-835386758820842947150764584995283142429365938956546582365112209887286708745269292758637517785161044974692875110825946751786997753939019 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (42268021920722677764626256276069982550305090883915843234744518953424246516987140844882754296495596141070627540171491371191748788341587148557743 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13128968087334902949062783924057456595386242736673665179632567689908946980263626089341469104679322962777162934637971689817492359927472217807491971863467554277977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanH0) + (((-q11EdgeS005G038082P01AtanDown) * q11EdgeS005G038082P01AtanP6) / (13 : Rat))) = N3.frac (-13128968087334902949062783924057456595386242736673665179632567689908946980263626089341469104679322962777162934637971689817492359927472217807491971863467554277977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-46795241271 : Int) * 1099511627776 - (-93590482543 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G038082P01AtanUp - q11EdgeS005G038082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13128968087334902949062783924057456595386242736673665179632567689908946980263626089341469104679322962777162934637971689817492359927472217807491971863467554277977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanH0) + (((-q11EdgeS005G038082P01AtanDown) * q11EdgeS005G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P01AtanUp - q11EdgeS005G038082P01AtanDown)) = N3.frac (-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G038082P01AtanSeries.lo = N3.frac (-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acf56b9f46887bb0
  have hBridge53 : q11EdgeS005G038082P01AtanSeries.hi = N3.frac (-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c7e54b54861d7e7
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanH0) - (((-q11EdgeS005G038082P01AtanDown) * q11EdgeS005G038082P01AtanP6) / (13 : Rat))) = q11EdgeS005G038082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G038082P01AtanDown * q11EdgeS005G038082P01AtanH0) + (((-q11EdgeS005G038082P01AtanDown) * q11EdgeS005G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P01AtanUp - q11EdgeS005G038082P01AtanDown)) = q11EdgeS005G038082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7b7de5c02cee2599 : q11EdgeS005G038082P01AtanShifted.lo = N3.frac (2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f192fc248b366a1 : q11EdgeS005G038082P01AtanShifted.hi = N3.frac (2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanShifted_exact : atanS q11EdgeS005G038082P01AtanReduced = q11EdgeS005G038082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P01AtanReduced q11EdgeS005G038082P01AtanRatio q11EdgeS005G038082P01AtanIndex q11EdgeS005G038082P01AtanSeries q11EdgeS005G038082P01AtanShifted
    q11EdgeS005G038082P01AtanIndex_exact q11EdgeS005G038082P01AtanRatio_exact q11EdgeS005G038082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P01AtanSeries.lo = N3.frac (-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acf56b9f46887bb0
  have hBridge9 : q11EdgeS005G038082P01AtanSeries.hi = N3.frac (-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c7e54b54861d7e7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13128968087335195866454694532214365455342235901652738793912393226702563759779973319369831825565378000264437649119229309266345748362674576626595179062407059436967 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G038082P01AtanSeries.lo) = N3.frac (2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13128968087194283785613800053994872548170209560431219576296224064418496255017301219366332762321003774364667938797077285705128598599146763743018431051845713300057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G038082P01AtanSeries.hi) = N3.frac (2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G038082P01AtanShifted.lo = N3.frac (2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b7de5c02cee2599
  have hBridge21 : q11EdgeS005G038082P01AtanShifted.hi = N3.frac (2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f192fc248b366a1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G038082P01AtanSeries.lo) = q11EdgeS005G038082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G038082P01AtanSeries.hi) = q11EdgeS005G038082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G038082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a9564159f00c85b4 : q11EdgeS005G038082P01AtanPositive.lo = N3.frac (20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fed5f5a8ca7f4a72 : q11EdgeS005G038082P01AtanPositive.hi = N3.frac (20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P01AtanPositive_exact : atanP q11EdgeS005G038082P01AtanMagnitude = q11EdgeS005G038082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P01AtanMagnitude q11EdgeS005G038082P01AtanReduced q11EdgeS005G038082P01AtanShifted q11EdgeS005G038082P01AtanPositive
    q11EdgeS005G038082P01AtanReduced_exact q11EdgeS005G038082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P01AtanMagnitude = N3.frac (240693877581078249527257) (38858681765712500000000) := by simp only [q11EdgeS005G038082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38858681765712500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 38858681765712500000000 < (240693877581078249527257 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P01AtanShifted.lo = N3.frac (2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b7de5c02cee2599
  have hBridge24 : q11EdgeS005G038082P01AtanShifted.hi = N3.frac (2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f192fc248b366a1
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2360131479845051951829434406042215506927417193728341182338616658338074253542013520781604920354370893495647519033889460722264017451287884125461103629407835996643079644061441783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P01AtanShifted.hi) = N3.frac (20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2360131479831613528563012202137102647031388096865916277030077184291460303105531500735131240245297097913102199540047598616878288413988053866723643687543003847380899591840784649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P01AtanShifted.lo) = N3.frac (20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P01AtanPositive.lo = N3.frac (20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9564159f00c85b4
  have hBridge46 : q11EdgeS005G038082P01AtanPositive.hi = N3.frac (20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fed5f5a8ca7f4a72
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P01AtanShifted.hi) = q11EdgeS005G038082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P01AtanShifted.lo) = q11EdgeS005G038082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P01AtanValue_exact : atanI q11EdgeS005G038082P01AtanArgument = q11EdgeS005G038082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P01AtanArgument q11EdgeS005G038082P01AtanMagnitude q11EdgeS005G038082P01AtanPositive q11EdgeS005G038082P01AtanValue
    q11EdgeS005G038082P01AtanMagnitude_exact q11EdgeS005G038082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P01AtanArgument = N3.frac (-240693877581078249527257) (38858681765712500000000) := by simp only [q11EdgeS005G038082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (38858681765712500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-240693877581078249527257 : Int) * 1 < (0 : Int) * 38858681765712500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P01AtanPositive.lo = N3.frac (20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9564159f00c85b4
  have hBridge10 : q11EdgeS005G038082P01AtanPositive.hi = N3.frac (20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fed5f5a8ca7f4a72
  have hBridge11 : (-q11EdgeS005G038082P01AtanPositive.hi) = N3.frac (-20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1551117363430 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6006812508846785127075660270489360254243387311288486975110367924317038638902775810593377727613108973778011949892075551249837648375766945208168217049124517986682871556555669504 rfl
  have hInt14 : (-20801241498628883401483681365694636665165416782012809882763504462863161777800307581711419880884114536235933077112215672172781772389007013239685223951626644061147611902936948471 : Int) * 1099511627776 < ((-1551117363430 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8738175484421385926398752718870560126916476785112498369117118043271996047002080721878312403268926302108157118760518788611181483735173807800550135477219674013317128443444330495 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P01AtanPositive.hi)) = N3.frac (-1551117363430) 1099511627776 := root129_rdn_cert (-1551117363430 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P01AtanPositive.lo) = N3.frac (-20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1551117363428 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6037527237046791163060584139883305114433526314356604930590226197423549416572947992129398252810631190075798556790349569345603792147716557294742081723611939127042802835100008447 rfl
  have hInt19 : (-20801241498615444978143534221823182950002015620203585375549165668334542900642688131827001027345516457991029306963963633687965198008444211281642668349207108146841840088084570377 : Int) * 1099511627776 ≤ (-1551117363428 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8707460756221379890413828849476615266726337782044380413637259770165485269331908540342291878071404085810370511862244770515415339963224195713976270802732252872957197164899991552 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P01AtanPositive.lo)) = N3.frac (-1551117363428) 1099511627776 := root129_rup_cert (-1551117363428 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P01AtanValue.lo = N3.frac (-775558681715) (549755813888) := by simp only [q11EdgeS005G038082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P01AtanValue.hi = N3.frac (-387779340857) (274877906944) := by simp only [q11EdgeS005G038082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1551117363430 : Int) * 549755813888 = (-775558681715 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P01AtanPositive.hi)) = q11EdgeS005G038082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1551117363428 : Int) * 274877906944 = (-387779340857 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P01AtanPositive.lo)) = q11EdgeS005G038082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P01 : EV := ⟨⟨((404419089883 : Rat) / 549755813888), ((101104772471 : Rat) / 137438953472)⟩, ⟨((-1402377845635 : Rat) / 2199023255552), ((-1402377845633 : Rat) / 2199023255552)⟩, ⟨((-775558681715 : Rat) / 549755813888), ((-387779340857 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G038082P01AtU_exact : edge q11EdgeS005G038082P01U q11EdgeS005G038082Y = q11EdgeS005G038082P01 := by
  refine q11Edge082_exact q11EdgeS005G038082P01U q11EdgeS005G038082Y q11EdgeS005G038082P01LogArgument q11EdgeS005G038082P01AtanArgument q11EdgeS005G038082P01LogValue q11EdgeS005G038082P01AtanValue q11EdgeS005G038082P01
    q11EdgeS005G038082P01LogArgument_exact q11EdgeS005G038082P01AtanArgument_exact q11EdgeS005G038082P01LogValue_exact q11EdgeS005G038082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P01U = N3.frac (-240693877581078249527257) (461332354495579302222500) := by simp only [q11EdgeS005G038082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (461332354495579302222500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-240693877581078249527257 : Int) * 1 < (0 : Int) * 461332354495579302222500 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P01LogValue.lo = N3.frac (-1402377845635) (1099511627776) := by simp only [q11EdgeS005G038082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P01LogValue.hi = N3.frac (-1402377845633) (1099511627776) := by simp only [q11EdgeS005G038082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-1402377845635 : Int) * (2199023255552 : Int) = (-1402377845635 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.lo) = N3.frac (-1402377845635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-1402377845633 : Int) * (2199023255552 : Int) = (-1402377845633 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.hi) = N3.frac (-1402377845633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P01AtanValue.lo = N3.frac (-775558681715) (549755813888) := by simp only [q11EdgeS005G038082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P01AtanValue.hi = N3.frac (-387779340857) (274877906944) := by simp only [q11EdgeS005G038082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-1402377845633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3601401101185 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.hi) - (1 : Rat)) = N3.frac (-3601401101185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (202896115214867627993102091812864000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-240693877581078249527257 : Int) * (-3601401101185 : Int) * (202896115214867627993102091812864000 : Int) = (173367039153796558393423113094499909 : Int) * 461332354495579302222500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.hi) - (1 : Rat))) = N3.frac (173367039153796558393423113094499909) (202896115214867627993102091812864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-775558681715 : Int) * (1585125900116153343696110092288 : Int) = (-188357425021241843673105859375 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P01AtanValue.lo) = N3.frac (-188357425021241843673105859375) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (202896115214867627993102091812864000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (202896115214867627993102091812864000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((173367039153796558393423113094499909 : Int) * 1585125900116153343696110092288 + (-188357425021241843673105859375 : Int) * 202896115214867627993102091812864000) * (202896115214867627993102091812864000 : Int) = (149257288751077602403265563094499909 : Int) * 202896115214867627993102091812864000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P01AtanValue.lo)) = N3.frac (149257288751077602403265563094499909) (202896115214867627993102091812864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-1402377845635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3601401101187 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3601401101187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-240693877581078249527257 : Int) * (-3601401101187 : Int) * (1014480576074338139965510459064320000 : Int) = (866835195769464179722277721971554059 : Int) * 461332354495579302222500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.lo) - (1 : Rat))) = N3.frac (866835195769464179722277721971554059) (1014480576074338139965510459064320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-387779340857 : Int) * (792562950058076671848055046144 : Int) = (-94178712510499488456035078125 : Int) * 184532941798231720889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P01AtanValue.hi) = N3.frac (-94178712510499488456035078125) (792562950058076671848055046144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1014480576074338139965510459064320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((866835195769464179722277721971554059 : Int) * 792562950058076671848055046144 + (-94178712510499488456035078125 : Int) * 1014480576074338139965510459064320000) * (1014480576074338139965510459064320000 : Int) = (746286443756024834498552821971554059 : Int) * 1014480576074338139965510459064320000 * 792562950058076671848055046144 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P01AtanValue.hi)) = N3.frac (746286443756024834498552821971554059) (1014480576074338139965510459064320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (202896115214867627993102091812864000 : Nat) := by decide +kernel
  have hInt79 : (808838179766 : Int) * 202896115214867627993102091812864000 ≤ (149257288751077602403265563094499909 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (149257288751077602403265563094499909 : Int) * 1099511627776 < ((808838179766 : Int)+1) * 202896115214867627993102091812864000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P01AtanValue.lo))) = N3.frac (808838179766) 1099511627776 := root129_rdn_cert (808838179766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1014480576074338139965510459064320000 : Nat) := by decide +kernel
  have hInt83 : ((808838179768 : Int)-1) * 1014480576074338139965510459064320000 < (746286443756024834498552821971554059 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (746286443756024834498552821971554059 : Int) * 1099511627776 ≤ (808838179768 : Int) * 1014480576074338139965510459064320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P01AtanValue.hi))) = N3.frac (808838179768) 1099511627776 := root129_rup_cert (808838179768 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P01.g.lo = N3.frac (404419089883) (549755813888) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (808838179766 : Int) * 549755813888 = (404419089883 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P01AtanValue.lo))) = q11EdgeS005G038082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P01.g.hi = N3.frac (101104772471) (137438953472) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (808838179768 : Int) * 137438953472 = (101104772471 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P01AtanValue.hi))) = q11EdgeS005G038082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P01.l.lo = N3.frac (-1402377845635) (2199023255552) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1402377845635 : Int) * 2199023255552 = (-1402377845635 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.lo) = q11EdgeS005G038082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P01.l.hi = N3.frac (-1402377845633) (2199023255552) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1402377845633 : Int) * 2199023255552 = (-1402377845633 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P01LogValue.hi) = q11EdgeS005G038082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P01.a.lo = N3.frac (-775558681715) (549755813888) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-775558681715 : Int) * 549755813888 = (-775558681715 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P01AtanValue.lo = q11EdgeS005G038082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P01.a.hi = N3.frac (-387779340857) (274877906944) := by simp only [q11EdgeS005G038082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-387779340857 : Int) * 274877906944 = (-387779340857 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P01AtanValue.hi = q11EdgeS005G038082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P01_exact : edge (q11EdgeS005G038082X - pinnedEdge 1) q11EdgeS005G038082Y = q11EdgeS005G038082P01 := by
  rw [q11EdgeS005G038082P01U_exact]
  exact q11EdgeS005G038082P01AtU_exact

end Li2Lean.P0.Q11Data
end
