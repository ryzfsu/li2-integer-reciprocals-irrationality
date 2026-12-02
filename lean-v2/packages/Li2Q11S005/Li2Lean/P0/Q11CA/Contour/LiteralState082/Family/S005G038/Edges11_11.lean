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

def q11EdgeS005G038082F02U : Rat := ((2171273283187424488724861 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082F02LogArgument : Rat := ((4720467658877773327478541323976101548117759469321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082F02AtanArgument : Rat := ((2171273283187424488724861 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082F02U_exact : q11EdgeS005G038082X + frequencyEdge 2 = q11EdgeS005G038082F02U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 2 + (5 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (2171273283187424488724861 : Int) * 922664708991158604445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X + frequencyEdge 2) = N3.frac (2171273283187424488724861) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082F02U = N3.frac (2171273283187424488724861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2171273283187424488724861 : Int) * 922664708991158604445000 = (2171273283187424488724861 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X + frequencyEdge 2) = q11EdgeS005G038082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082F02LogArgument_exact : q11EdgeS005G038082F02U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082F02LogArgument := by
  have hBridge1 : q11EdgeS005G038082F02U = N3.frac (2171273283187424488724861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2171273283187424488724861 : Int) * (2171273283187424488724861 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (4714427670283497658931578793351101548117759469321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F02U * q11EdgeS005G038082F02U) = N3.frac (4714427670283497658931578793351101548117759469321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02U ^ 2) = (q11EdgeS005G038082F02U * q11EdgeS005G038082F02U) := pow_two q11EdgeS005G038082F02U
  have hBridge8 : (q11EdgeS005G038082F02U ^ 2) = N3.frac (4714427670283497658931578793351101548117759469321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15543472706285000000 : Int) * (15543472706285000000 : Int) * (34052406608709575747450489331414398950321 : Int) = (241599543771026741878501225000000000000 : Int) * 184532941798231720889 * 184532941798231720889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G038082Y * q11EdgeS005G038082Y) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G038082Y ^ 2) = (q11EdgeS005G038082Y * q11EdgeS005G038082Y) := pow_two q11EdgeS005G038082Y
  have hBridge16 : (q11EdgeS005G038082Y ^ 2) = N3.frac (241599543771026741878501225000000000000) (34052406608709575747450489331414398950321) := hBridge15.trans hBridge14
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34052406608709575747450489331414398950321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4714427670283497658931578793351101548117759469321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (4720467658877773327478541323976101548117759469321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082F02U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (4720467658877773327478541323976101548117759469321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082F02LogArgument = N3.frac (4720467658877773327478541323976101548117759469321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4720467658877773327478541323976101548117759469321 : Int) * 851310165217739393686262233285359973758025000000 = (4720467658877773327478541323976101548117759469321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082F02U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082F02AtanArgument_exact : q11EdgeS005G038082F02U / q11EdgeS005G038082Y = q11EdgeS005G038082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G038082F02U = N3.frac (2171273283187424488724861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2171273283187424488724861 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (2171273283187424488724861 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F02U / q11EdgeS005G038082Y) = N3.frac (2171273283187424488724861) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082F02AtanArgument = N3.frac (2171273283187424488724861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2171273283187424488724861 : Int) * 77717363531425000000000 = (2171273283187424488724861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F02U / q11EdgeS005G038082Y) = q11EdgeS005G038082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082F02LogK : Int := 3
def q11EdgeS005G038082F02LogDown : Rat := ((95261421959 : Rat) / 137438953472)
def q11EdgeS005G038082F02LogUp : Rat := ((762091375673 : Rat) / 1099511627776)
def q11EdgeS005G038082F02LogY : Rat := ((-42177531513 : Rat) / 232700375431)
theorem q11EdgeS005G038082F02LogK_exact : logRed q11EdgeS005G038082F02LogArgument = q11EdgeS005G038082F02LogK := by
  have hBridge1 : q11EdgeS005G038082F02LogArgument = N3.frac (4720467658877773327478541323976101548117759469321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-146776021814294373115511176021386805830128214919 : Int) * 4720467658877773327478541323976101548117759469321 + (813864901866765207919433895173667718276516507539 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082F02LogArgument.num = (4720467658877773327478541323976101548117759469321 : Int) ∧ q11EdgeS005G038082F02LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (-146776021814294373115511176021386805830128214919) (813864901866765207919433895173667718276516507539) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 161 ≤ 4720467658877773327478541323976101548117759469321 := by decide +kernel
  have hInt6 : (4720467658877773327478541323976101548117759469321 : Nat) < 2 ^ (161 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4720467658877773327478541323976101548117759469321 = 161 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3405240660870957574745048933141439895032100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4720467658877773327478541323976101548117759469321 : Int) * 1 * (3405240660870957574745048933141439895032100000000 : Int) = (4720467658877773327478541323976101548117759469321 : Int) * 851310165217739393686262233285359973758025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F02LogArgument / pow2z (2 : Int)) = N3.frac (4720467658877773327478541323976101548117759469321) (3405240660870957574745048933141439895032100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3405240660870957574745048933141439895032100000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3405240660870957574745048933141439895032100000000 < (4720467658877773327478541323976101548117759469321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G038082F02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (161 : Int) - 159 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082F02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4720467658877773327478541323976101548117759469321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G038082F02LogArgument (2) he hBridge42
theorem q11EdgeS005G038082F02LogDown_exact : rdn (q11EdgeS005G038082F02LogArgument / pow2z q11EdgeS005G038082F02LogK) = q11EdgeS005G038082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G038082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogArgument = N3.frac (4720467658877773327478541323976101548117759469321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6810481321741915149490097866282879790064200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4720467658877773327478541323976101548117759469321 : Int) * 1 * (6810481321741915149490097866282879790064200000000 : Int) = (4720467658877773327478541323976101548117759469321 : Int) * 851310165217739393686262233285359973758025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F02LogArgument / pow2z q11EdgeS005G038082F02LogK) = N3.frac (4720467658877773327478541323976101548117759469321) (6810481321741915149490097866282879790064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6810481321741915149490097866282879790064200000000 : Nat) := by decide +kernel
  have hInt17 : (762091375672 : Int) * 6810481321741915149490097866282879790064200000000 ≤ (4720467658877773327478541323976101548117759469321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4720467658877773327478541323976101548117759469321 : Int) * 1099511627776 < ((762091375672 : Int)+1) * 6810481321741915149490097866282879790064200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082F02LogArgument / pow2z q11EdgeS005G038082F02LogK)) = N3.frac (762091375672) 1099511627776 := root129_rdn_cert (762091375672 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082F02LogDown = N3.frac (95261421959) (137438953472) := by simp only [q11EdgeS005G038082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (762091375672 : Int) * 137438953472 = (95261421959 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082F02LogArgument / pow2z q11EdgeS005G038082F02LogK)) = q11EdgeS005G038082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082F02LogUp_exact : rup (q11EdgeS005G038082F02LogArgument / pow2z q11EdgeS005G038082F02LogK) = q11EdgeS005G038082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G038082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogArgument = N3.frac (4720467658877773327478541323976101548117759469321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6810481321741915149490097866282879790064200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4720467658877773327478541323976101548117759469321 : Int) * 1 * (6810481321741915149490097866282879790064200000000 : Int) = (4720467658877773327478541323976101548117759469321 : Int) * 851310165217739393686262233285359973758025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F02LogArgument / pow2z q11EdgeS005G038082F02LogK) = N3.frac (4720467658877773327478541323976101548117759469321) (6810481321741915149490097866282879790064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6810481321741915149490097866282879790064200000000 : Nat) := by decide +kernel
  have hInt17 : ((762091375673 : Int)-1) * 6810481321741915149490097866282879790064200000000 < (4720467658877773327478541323976101548117759469321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4720467658877773327478541323976101548117759469321 : Int) * 1099511627776 ≤ (762091375673 : Int) * 6810481321741915149490097866282879790064200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082F02LogArgument / pow2z q11EdgeS005G038082F02LogK)) = N3.frac (762091375673) 1099511627776 := root129_rup_cert (762091375673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082F02LogUp = N3.frac (762091375673) (1099511627776) := by simp only [q11EdgeS005G038082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (762091375673 : Int) * 1099511627776 = (762091375673 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082F02LogArgument / pow2z q11EdgeS005G038082F02LogK)) = q11EdgeS005G038082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082F02LogY_exact : logCoordinate q11EdgeS005G038082F02LogDown = q11EdgeS005G038082F02LogY := by
  have hBridge1 : q11EdgeS005G038082F02LogDown = N3.frac (95261421959) (137438953472) := by simp only [q11EdgeS005G038082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((95261421959 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-42177531513 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082F02LogDown - (1 : Rat)) = N3.frac (-42177531513) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((95261421959 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (232700375431 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082F02LogDown + (1 : Rat)) = N3.frac (232700375431) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-42177531513 : Int) * 137438953472 * (232700375431 : Int) = (-42177531513 : Int) * 137438953472 * (232700375431 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082F02LogDown - (1 : Rat)) / (q11EdgeS005G038082F02LogDown + (1 : Rat))) = N3.frac (-42177531513) (232700375431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082F02LogDown = ((q11EdgeS005G038082F02LogDown - (1 : Rat)) / (q11EdgeS005G038082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082F02LogDown = N3.frac (-42177531513) (232700375431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-42177531513 : Int) * 232700375431 = (-42177531513 : Int) * 232700375431 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082F02LogDown = q11EdgeS005G038082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082F02LogH0 : Rat := ((181241043321775484350727744865393588516027889824996974869571974443088218050486034829482957696300463481013780222160972 : Rat) / 179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385)
def q11EdgeS005G038082F02LogH1 : Rat := ((3376889387273397433795191257881055994898060041849084944680085596782851929787542768927071727969 : Rat) / 9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355)
def q11EdgeS005G038082F02LogH2 : Rat := ((12520101995946996730963499503682823896552502760436966720091856246217312 : Rat) / 61128428819825967957165404458128376238335274235477203409352604157191185)
def q11EdgeS005G038082F02LogH3 : Rat := ((33100109362855748879174783680967093763095122135 : Rat) / 225776668816383198474347224337910063156860982317)
def q11EdgeS005G038082F02LogH4 : Rat := ((611654609463782805415892 : Rat) / 5360797007847106495140339)
def q11EdgeS005G038082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F02LogP1 : Rat := ((1778944164530108069169 : Rat) / 54149464725728348435761)
def q11EdgeS005G038082F02LogP2 : Rat := ((3164642340515724208156016324430085288350561 : Rat) / 2932164530082898681485028887505325495543649121)
def q11EdgeS005G038082F02LogP3 : Rat := ((5629722024485350771073922021502928105387964473617512500507953809 : Rat) / 158775139791755760927702349241891886333338374637603125738578192616081)
def q11EdgeS005G038082F02LogP4 : Rat := ((10014961143384840930052976630923398601378482873608243023736218456371113201416029014721 : Rat) / 8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641)
def q11EdgeS005G038082F02LogP5 : Rat := ((17816056684020241693108373570944147499667896033299436207280259675825801450122873837502370375925030787236849 : Rat) / 465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801)
def q11EdgeS005G038082F02LogP6 : Rat := ((31693770072975436426796047244009322532048547257986469140380510518972468287919768968449723024218086641917640967218242072077608481 : Rat) / 25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561)
theorem q11EdgeS005G038082F02LogH6_exact : hsum (q11EdgeS005G038082F02LogY ^ 2) 6 0 = q11EdgeS005G038082F02LogH6 := by
  have hBridge1 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge8 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082F02LogH5_exact : hsum (q11EdgeS005G038082F02LogY ^ 2) 5 1 = q11EdgeS005G038082F02LogH5 := by
  have hBridge1 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge8 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1778944164530108069169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 54149464725728348435761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH6)) = q11EdgeS005G038082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 5 0 q11EdgeS005G038082F02LogH6 q11EdgeS005G038082F02LogH5 q11EdgeS005G038082F02LogH6_exact hBridge32
theorem q11EdgeS005G038082F02LogH4_exact : hsum (q11EdgeS005G038082F02LogY ^ 2) 4 2 = q11EdgeS005G038082F02LogH4 := by
  have hBridge1 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge8 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogH4 = N3.frac (611654609463782805415892) (5360797007847106495140339) := by simp only [q11EdgeS005G038082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (595644111983011832793371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1778944164530108069169 : Int) * (1 : Int) * (595644111983011832793371 : Int) = (1778944164530108069169 : Int) * 54149464725728348435761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH5) = N3.frac (1778944164530108069169) (595644111983011832793371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (595644111983011832793371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5360797007847106495140339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 595644111983011832793371 + (1778944164530108069169 : Int) * 9) * (5360797007847106495140339 : Int) = (611654609463782805415892 : Int) * 9 * 595644111983011832793371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH5)) = N3.frac (611654609463782805415892) (5360797007847106495140339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5360797007847106495140339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5360797007847106495140339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (611654609463782805415892 : Int) * 5360797007847106495140339 = (611654609463782805415892 : Int) * 5360797007847106495140339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH5)) = q11EdgeS005G038082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 4 1 q11EdgeS005G038082F02LogH5 q11EdgeS005G038082F02LogH4 q11EdgeS005G038082F02LogH5_exact hBridge32
theorem q11EdgeS005G038082F02LogH3_exact : hsum (q11EdgeS005G038082F02LogY ^ 2) 3 3 = q11EdgeS005G038082F02LogH3 := by
  have hBridge1 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge8 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogH3 = N3.frac (33100109362855748879174783680967093763095122135) (225776668816383198474347224337910063156860982317) := by simp only [q11EdgeS005G038082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F02LogH4 = N3.frac (611654609463782805415892) (5360797007847106495140339) := by simp only [q11EdgeS005G038082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5360797007847106495140339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32253809830911885496335317762558580450980140331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1778944164530108069169 : Int) * (611654609463782805415892 : Int) * (32253809830911885496335317762558580450980140331 : Int) = (120899933134837626119923702629787616016425972 : Int) * 54149464725728348435761 * 5360797007847106495140339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH4) = N3.frac (120899933134837626119923702629787616016425972) (32253809830911885496335317762558580450980140331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32253809830911885496335317762558580450980140331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (225776668816383198474347224337910063156860982317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 32253809830911885496335317762558580450980140331 + (120899933134837626119923702629787616016425972 : Int) * 7) * (225776668816383198474347224337910063156860982317 : Int) = (33100109362855748879174783680967093763095122135 : Int) * 7 * 32253809830911885496335317762558580450980140331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH4)) = N3.frac (33100109362855748879174783680967093763095122135) (225776668816383198474347224337910063156860982317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (225776668816383198474347224337910063156860982317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (225776668816383198474347224337910063156860982317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33100109362855748879174783680967093763095122135 : Int) * 225776668816383198474347224337910063156860982317 = (33100109362855748879174783680967093763095122135 : Int) * 225776668816383198474347224337910063156860982317 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH4)) = q11EdgeS005G038082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 3 2 q11EdgeS005G038082F02LogH4 q11EdgeS005G038082F02LogH3 q11EdgeS005G038082F02LogH4_exact hBridge32
theorem q11EdgeS005G038082F02LogH2_exact : hsum (q11EdgeS005G038082F02LogY ^ 2) 2 4 = q11EdgeS005G038082F02LogH2 := by
  have hBridge1 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge8 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogH2 = N3.frac (12520101995946996730963499503682823896552502760436966720091856246217312) (61128428819825967957165404458128376238335274235477203409352604157191185) := by simp only [q11EdgeS005G038082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F02LogH3 = N3.frac (33100109362855748879174783680967093763095122135) (225776668816383198474347224337910063156860982317) := by simp only [q11EdgeS005G038082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (225776668816383198474347224337910063156860982317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12225685763965193591433080891625675247667054847095440681870520831438237 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1778944164530108069169 : Int) * (33100109362855748879174783680967093763095122135 : Int) * (12225685763965193591433080891625675247667054847095440681870520831438237 : Int) = (58883246396360627906083722411429729777089582668305207644267082955815 : Int) * 54149464725728348435761 * 225776668816383198474347224337910063156860982317 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH3) = N3.frac (58883246396360627906083722411429729777089582668305207644267082955815) (12225685763965193591433080891625675247667054847095440681870520831438237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12225685763965193591433080891625675247667054847095440681870520831438237 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61128428819825967957165404458128376238335274235477203409352604157191185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12225685763965193591433080891625675247667054847095440681870520831438237 + (58883246396360627906083722411429729777089582668305207644267082955815 : Int) * 5) * (61128428819825967957165404458128376238335274235477203409352604157191185 : Int) = (12520101995946996730963499503682823896552502760436966720091856246217312 : Int) * 5 * 12225685763965193591433080891625675247667054847095440681870520831438237 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH3)) = N3.frac (12520101995946996730963499503682823896552502760436966720091856246217312) (61128428819825967957165404458128376238335274235477203409352604157191185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61128428819825967957165404458128376238335274235477203409352604157191185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61128428819825967957165404458128376238335274235477203409352604157191185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12520101995946996730963499503682823896552502760436966720091856246217312 : Int) * 61128428819825967957165404458128376238335274235477203409352604157191185 = (12520101995946996730963499503682823896552502760436966720091856246217312 : Int) * 61128428819825967957165404458128376238335274235477203409352604157191185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH3)) = q11EdgeS005G038082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 2 3 q11EdgeS005G038082F02LogH3 q11EdgeS005G038082F02LogH2 q11EdgeS005G038082F02LogH3_exact hBridge32
theorem q11EdgeS005G038082F02LogH1_exact : hsum (q11EdgeS005G038082F02LogY ^ 2) 1 5 = q11EdgeS005G038082F02LogH1 := by
  have hBridge1 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge8 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogH1 = N3.frac (3376889387273397433795191257881055994898060041849084944680085596782851929787542768927071727969) (9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355) := by simp only [q11EdgeS005G038082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F02LogH2 = N3.frac (12520101995946996730963499503682823896552502760436966720091856246217312) (61128428819825967957165404458128376238335274235477203409352604157191185) := by simp only [q11EdgeS005G038082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61128428819825967957165404458128376238335274235477203409352604157191185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3310071700118362428046956254761629379627886823592092547868467360171289212634031150354167966785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1778944164530108069169 : Int) * (12520101995946996730963499503682823896552502760436966720091856246217312 : Int) * (3310071700118362428046956254761629379627886823592092547868467360171289212634031150354167966785 : Int) = (22272562385011668582745001039808871756724406085664132270539412203854239051170539524301253728 : Int) * 54149464725728348435761 * 61128428819825967957165404458128376238335274235477203409352604157191185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH2) = N3.frac (22272562385011668582745001039808871756724406085664132270539412203854239051170539524301253728) (3310071700118362428046956254761629379627886823592092547868467360171289212634031150354167966785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3310071700118362428046956254761629379627886823592092547868467360171289212634031150354167966785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3310071700118362428046956254761629379627886823592092547868467360171289212634031150354167966785 + (22272562385011668582745001039808871756724406085664132270539412203854239051170539524301253728 : Int) * 3) * (9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355 : Int) = (3376889387273397433795191257881055994898060041849084944680085596782851929787542768927071727969 : Int) * 3 * 3310071700118362428046956254761629379627886823592092547868467360171289212634031150354167966785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH2)) = N3.frac (3376889387273397433795191257881055994898060041849084944680085596782851929787542768927071727969) (9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3376889387273397433795191257881055994898060041849084944680085596782851929787542768927071727969 : Int) * 9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355 = (3376889387273397433795191257881055994898060041849084944680085596782851929787542768927071727969 : Int) * 9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH2)) = q11EdgeS005G038082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 1 4 q11EdgeS005G038082F02LogH2 q11EdgeS005G038082F02LogH1 q11EdgeS005G038082F02LogH2_exact hBridge32
theorem q11EdgeS005G038082F02LogH0_exact : hsum (q11EdgeS005G038082F02LogY ^ 2) 0 6 = q11EdgeS005G038082F02LogH0 := by
  have hBridge1 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge8 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082F02LogH0 = N3.frac (181241043321775484350727744865393588516027889824996974869571974443088218050486034829482957696300463481013780222160972) (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385) := by simp only [q11EdgeS005G038082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082F02LogH1 = N3.frac (3376889387273397433795191257881055994898060041849084944680085596782851929787542768927071727969) (9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355) := by simp only [q11EdgeS005G038082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1778944164530108069169 : Int) * (3376889387273397433795191257881055994898060041849084944680085596782851929787542768927071727969 : Int) * (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 : Int) = (2002432556584554183395773351539750637931170878029069451615783625310379656629297227784038215234928682134271667962587 : Int) * 54149464725728348435761 * 9930215100355087284140868764284888138883660470776277643605402080513867637902093451062503900355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH1) = N3.frac (2002432556584554183395773351539750637931170878029069451615783625310379656629297227784038215234928682134271667962587) (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 + (2002432556584554183395773351539750637931170878029069451615783625310379656629297227784038215234928682134271667962587 : Int) * 1) * (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 : Int) = (181241043321775484350727744865393588516027889824996974869571974443088218050486034829482957696300463481013780222160972 : Int) * 1 * 179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH1)) = N3.frac (181241043321775484350727744865393588516027889824996974869571974443088218050486034829482957696300463481013780222160972) (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (181241043321775484350727744865393588516027889824996974869571974443088218050486034829482957696300463481013780222160972 : Int) * 179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 = (181241043321775484350727744865393588516027889824996974869571974443088218050486034829482957696300463481013780222160972 : Int) * 179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082F02LogY ^ 2) * q11EdgeS005G038082F02LogH1)) = q11EdgeS005G038082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 0 5 q11EdgeS005G038082F02LogH1 q11EdgeS005G038082F02LogH0 q11EdgeS005G038082F02LogH1_exact hBridge32
theorem q11EdgeS005G038082F02LogP0_exact : (q11EdgeS005G038082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F02LogP0 := by
  have hBridge1 : q11EdgeS005G038082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082F02LogP1_exact : (q11EdgeS005G038082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F02LogP1 := by
  have hBridge1 : q11EdgeS005G038082F02LogP1 = N3.frac (1778944164530108069169) (54149464725728348435761) := by simp only [q11EdgeS005G038082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge10 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1778944164530108069169 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 1 * 54149464725728348435761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F02LogP0 * (q11EdgeS005G038082F02LogY ^ 2)) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1778944164530108069169 : Int) * 54149464725728348435761 = (1778944164530108069169 : Int) * 54149464725728348435761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F02LogP0 * (q11EdgeS005G038082F02LogY ^ 2)) = q11EdgeS005G038082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 0 q11EdgeS005G038082F02LogP0 q11EdgeS005G038082F02LogP1 q11EdgeS005G038082F02LogP0_exact hBridge19
theorem q11EdgeS005G038082F02LogP2_exact : (q11EdgeS005G038082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F02LogP2 := by
  have hBridge1 : q11EdgeS005G038082F02LogP2 = N3.frac (3164642340515724208156016324430085288350561) (2932164530082898681485028887505325495543649121) := by simp only [q11EdgeS005G038082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F02LogP1 = N3.frac (1778944164530108069169) (54149464725728348435761) := by simp only [q11EdgeS005G038082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge10 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge9.trans hBridge8
  have hInt11 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2932164530082898681485028887505325495543649121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1778944164530108069169 : Int) * (1778944164530108069169 : Int) * (2932164530082898681485028887505325495543649121 : Int) = (3164642340515724208156016324430085288350561 : Int) * 54149464725728348435761 * 54149464725728348435761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F02LogP1 * (q11EdgeS005G038082F02LogY ^ 2)) = N3.frac (3164642340515724208156016324430085288350561) (2932164530082898681485028887505325495543649121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2932164530082898681485028887505325495543649121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2932164530082898681485028887505325495543649121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3164642340515724208156016324430085288350561 : Int) * 2932164530082898681485028887505325495543649121 = (3164642340515724208156016324430085288350561 : Int) * 2932164530082898681485028887505325495543649121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F02LogP1 * (q11EdgeS005G038082F02LogY ^ 2)) = q11EdgeS005G038082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 1 q11EdgeS005G038082F02LogP1 q11EdgeS005G038082F02LogP2 q11EdgeS005G038082F02LogP1_exact hBridge19
theorem q11EdgeS005G038082F02LogP3_exact : (q11EdgeS005G038082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F02LogP3 := by
  have hBridge1 : q11EdgeS005G038082F02LogP3 = N3.frac (5629722024485350771073922021502928105387964473617512500507953809) (158775139791755760927702349241891886333338374637603125738578192616081) := by simp only [q11EdgeS005G038082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F02LogP2 = N3.frac (3164642340515724208156016324430085288350561) (2932164530082898681485028887505325495543649121) := by simp only [q11EdgeS005G038082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge10 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge9.trans hBridge8
  have hInt11 : (2932164530082898681485028887505325495543649121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (158775139791755760927702349241891886333338374637603125738578192616081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3164642340515724208156016324430085288350561 : Int) * (1778944164530108069169 : Int) * (158775139791755760927702349241891886333338374637603125738578192616081 : Int) = (5629722024485350771073922021502928105387964473617512500507953809 : Int) * 2932164530082898681485028887505325495543649121 * 54149464725728348435761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F02LogP2 * (q11EdgeS005G038082F02LogY ^ 2)) = N3.frac (5629722024485350771073922021502928105387964473617512500507953809) (158775139791755760927702349241891886333338374637603125738578192616081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158775139791755760927702349241891886333338374637603125738578192616081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (158775139791755760927702349241891886333338374637603125738578192616081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5629722024485350771073922021502928105387964473617512500507953809 : Int) * 158775139791755760927702349241891886333338374637603125738578192616081 = (5629722024485350771073922021502928105387964473617512500507953809 : Int) * 158775139791755760927702349241891886333338374637603125738578192616081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F02LogP2 * (q11EdgeS005G038082F02LogY ^ 2)) = q11EdgeS005G038082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 2 q11EdgeS005G038082F02LogP2 q11EdgeS005G038082F02LogP3 q11EdgeS005G038082F02LogP2_exact hBridge19
theorem q11EdgeS005G038082F02LogP4_exact : (q11EdgeS005G038082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F02LogP4 := by
  have hBridge1 : q11EdgeS005G038082F02LogP4 = N3.frac (10014961143384840930052976630923398601378482873608243023736218456371113201416029014721) (8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641) := by simp only [q11EdgeS005G038082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F02LogP3 = N3.frac (5629722024485350771073922021502928105387964473617512500507953809) (158775139791755760927702349241891886333338374637603125738578192616081) := by simp only [q11EdgeS005G038082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge10 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge9.trans hBridge8
  have hInt11 : (158775139791755760927702349241891886333338374637603125738578192616081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5629722024485350771073922021502928105387964473617512500507953809 : Int) * (1778944164530108069169 : Int) * (8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641 : Int) = (10014961143384840930052976630923398601378482873608243023736218456371113201416029014721 : Int) * 158775139791755760927702349241891886333338374637603125738578192616081 * 54149464725728348435761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F02LogP3 * (q11EdgeS005G038082F02LogY ^ 2)) = N3.frac (10014961143384840930052976630923398601378482873608243023736218456371113201416029014721) (8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10014961143384840930052976630923398601378482873608243023736218456371113201416029014721 : Int) * 8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641 = (10014961143384840930052976630923398601378482873608243023736218456371113201416029014721 : Int) * 8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F02LogP3 * (q11EdgeS005G038082F02LogY ^ 2)) = q11EdgeS005G038082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 3 q11EdgeS005G038082F02LogP3 q11EdgeS005G038082F02LogP4 q11EdgeS005G038082F02LogP3_exact hBridge19
theorem q11EdgeS005G038082F02LogP5_exact : (q11EdgeS005G038082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F02LogP5 := by
  have hBridge1 : q11EdgeS005G038082F02LogP5 = N3.frac (17816056684020241693108373570944147499667896033299436207280259675825801450122873837502370375925030787236849) (465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801) := by simp only [q11EdgeS005G038082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F02LogP4 = N3.frac (10014961143384840930052976630923398601378482873608243023736218456371113201416029014721) (8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641) := by simp only [q11EdgeS005G038082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge10 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge9.trans hBridge8
  have hInt11 : (8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10014961143384840930052976630923398601378482873608243023736218456371113201416029014721 : Int) * (1778944164530108069169 : Int) * (465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801 : Int) = (17816056684020241693108373570944147499667896033299436207280259675825801450122873837502370375925030787236849 : Int) * 8597588831476266046875211051328907479552952788550889734723291844600751201646834156764072641 * 54149464725728348435761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F02LogP4 * (q11EdgeS005G038082F02LogY ^ 2)) = N3.frac (17816056684020241693108373570944147499667896033299436207280259675825801450122873837502370375925030787236849) (465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17816056684020241693108373570944147499667896033299436207280259675825801450122873837502370375925030787236849 : Int) * 465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801 = (17816056684020241693108373570944147499667896033299436207280259675825801450122873837502370375925030787236849 : Int) * 465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F02LogP4 * (q11EdgeS005G038082F02LogY ^ 2)) = q11EdgeS005G038082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 4 q11EdgeS005G038082F02LogP4 q11EdgeS005G038082F02LogP5 q11EdgeS005G038082F02LogP4_exact hBridge19
theorem q11EdgeS005G038082F02LogP6_exact : (q11EdgeS005G038082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F02LogP6 := by
  have hBridge1 : q11EdgeS005G038082F02LogP6 = N3.frac (31693770072975436426796047244009322532048547257986469140380510518972468287919768968449723024218086641917640967218242072077608481) (25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561) := by simp only [q11EdgeS005G038082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082F02LogP5 = N3.frac (17816056684020241693108373570944147499667896033299436207280259675825801450122873837502370375925030787236849) (465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801) := by simp only [q11EdgeS005G038082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge10 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge9.trans hBridge8
  have hInt11 : (465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17816056684020241693108373570944147499667896033299436207280259675825801450122873837502370375925030787236849 : Int) * (1778944164530108069169 : Int) * (25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561 : Int) = (31693770072975436426796047244009322532048547257986469140380510518972468287919768968449723024218086641917640967218242072077608481 : Int) * 465554833156340078356706419516503475008043425836280273812873222903319060763264253510906284366403986490596126114801 * 54149464725728348435761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082F02LogP5 * (q11EdgeS005G038082F02LogY ^ 2)) = N3.frac (31693770072975436426796047244009322532048547257986469140380510518972468287919768968449723024218086641917640967218242072077608481) (25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31693770072975436426796047244009322532048547257986469140380510518972468287919768968449723024218086641917640967218242072077608481 : Int) * 25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561 = (31693770072975436426796047244009322532048547257986469140380510518972468287919768968449723024218086641917640967218242072077608481 : Int) * 25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082F02LogP5 * (q11EdgeS005G038082F02LogY ^ 2)) = q11EdgeS005G038082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02LogY ^ 2) 5 q11EdgeS005G038082F02LogP5 q11EdgeS005G038082F02LogP6 q11EdgeS005G038082F02LogP5_exact hBridge19
def q11EdgeS005G038082F02LogPositive : QI := ⟨((1883338755609 : Rat) / 1099511627776), ((235417344581 : Rat) / 137438953472)⟩
theorem q11EdgeS005G038082F02LogPositive_exact : logPos q11EdgeS005G038082F02LogArgument q11EdgeS005G038082F02LogK = q11EdgeS005G038082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082F02LogArgument q11EdgeS005G038082F02LogK q11EdgeS005G038082F02LogDown q11EdgeS005G038082F02LogUp q11EdgeS005G038082F02LogY q11EdgeS005G038082F02LogH0 q11EdgeS005G038082F02LogP6 q11EdgeS005G038082F02LogPositive
    q11EdgeS005G038082F02LogDown_exact q11EdgeS005G038082F02LogUp_exact q11EdgeS005G038082F02LogY_exact q11EdgeS005G038082F02LogH0_exact q11EdgeS005G038082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F02LogDown = N3.frac (95261421959) (137438953472) := by simp only [q11EdgeS005G038082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F02LogUp = N3.frac (762091375673) (1099511627776) := by simp only [q11EdgeS005G038082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F02LogY = N3.frac (-42177531513) (232700375431) := by simp only [q11EdgeS005G038082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082F02LogH0 = N3.frac (181241043321775484350727744865393588516027889824996974869571974443088218050486034829482957696300463481013780222160972) (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385) := by simp only [q11EdgeS005G038082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082F02LogP6 = N3.frac (31693770072975436426796047244009322532048547257986469140380510518972468287919768968449723024218086641917640967218242072077608481) (25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561) := by simp only [q11EdgeS005G038082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (95261421959 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (232700375431 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-42177531513 : Int) * 1 < (0 : Int) * 232700375431 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G038082F02LogY) = N3.frac (42177531513) (232700375431) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42177531513) (232700375431))
  have hInt18 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-42177531513 : Int) * (181241043321775484350727744865393588516027889824996974869571974443088218050486034829482957696300463481013780222160972 : Int) * (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 : Int) = (-7644299816153183690313657803543562022782921228680701962691041016894983941863390158986933029732158681986964392507450537488710636 : Int) * 232700375431 * 179238610765190930167331971513853837878096718946967905417956190817777838393856737601698919481065534798879508554198385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0) = N3.frac (-7644299816153183690313657803543562022782921228680701962691041016894983941863390158986933029732158681986964392507450537488710636) (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7644299816153183690313657803543562022782921228680701962691041016894983941863390158986933029732158681986964392507450537488710636 : Int) * (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 : Int) = (-15288599632306367380627315607087124045565842457361403925382082033789967883726780317973866059464317363973928785014901074977421272 : Int) * 1 * 41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) = N3.frac (-15288599632306367380627315607087124045565842457361403925382082033789967883726780317973866059464317363973928785014901074977421272) (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5866270589642666369001808647586263552773011837442350164970828794800080091982332785078250590815787715389565766556140809396401122671637503143533554791 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42177531513 : Int) * (31693770072975436426796047244009322532048547257986469140380510518972468287919768968449723024218086641917640967218242072077608481 : Int) * (5866270589642666369001808647586263552773011837442350164970828794800080091982332785078250590815787715389565766556140809396401122671637503143533554791 : Int) = (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753 : Int) * 232700375431 * 25209545015891583617570603865220815767326718926536041498144534185214724549347144388184296477856367586143646467816088314286846590659798561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) = N3.frac (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753) (5866270589642666369001808647586263552773011837442350164970828794800080091982332785078250590815787715389565766556140809396401122671637503143533554791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (232700375431 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-42177531513 : Int) * (-42177531513 : Int) * (54149464725728348435761 : Int) = (1778944164530108069169 : Int) * 232700375431 * 232700375431 := by decide +kernel
  have hBridge37 : (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) = N3.frac (1778944164530108069169) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G038082F02LogY ^ 2) = (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogY) := pow_two q11EdgeS005G038082F02LogY
  have hBridge39 : (q11EdgeS005G038082F02LogY ^ 2) = N3.frac (1778944164530108069169) (54149464725728348435761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 54149464725728348435761 - (1778944164530108069169 : Int) * 1) * (54149464725728348435761 : Int) = (52370520561198240366592 : Int) * 1 * 54149464725728348435761 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2)) = N3.frac (52370520561198240366592) (54149464725728348435761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5866270589642666369001808647586263552773011837442350164970828794800080091982332785078250590815787715389565766556140809396401122671637503143533554791 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (54149464725728348435761 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5673549057013350998955827484355561426290843482706954001579341871705842609196465466655409248567809159006348353461570313770941845150810210830754250752 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (52370520561198240366592 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753 : Int) * 54149464725728348435761 * (5673549057013350998955827484355561426290843482706954001579341871705842609196465466655409248567809159006348353461570313770941845150810210830754250752 : Int) = (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753 : Int) * 5866270589642666369001808647586263552773011837442350164970828794800080091982332785078250590815787715389565766556140809396401122671637503143533554791 * (52370520561198240366592 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))) = N3.frac (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753) (5673549057013350998955827484355561426290843482706954001579341871705842609196465466655409248567809159006348353461570313770941845150810210830754250752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5673549057013350998955827484355561426290843482706954001579341871705842609196465466655409248567809159006348353461570313770941845150810210830754250752 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753 : Int) * (2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376 : Int) = (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753 : Int) * 1 * 5673549057013350998955827484355561426290843482706954001579341871705842609196465466655409248567809159006348353461570313770941845150810210830754250752 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2)))) = N3.frac (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753) (2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G038082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G038082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G038082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G038082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((762091375673 : Int) * 137438953472 - (95261421959 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G038082F02LogUp - q11EdgeS005G038082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (762091375672 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (95261421959 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (762091375672 : Int) = (1 : Int) * 1099511627776 * (95261421959 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082F02LogUp - q11EdgeS005G038082F02LogDown) / q11EdgeS005G038082F02LogDown) = N3.frac (1) (762091375672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-15288599632306367380627315607087124045565842457361403925382082033789967883726780317973866059464317363973928785014901074977421272 : Int) * 2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376 - (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753 : Int) * 41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935) * (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) = (-36394178292042614072206662091867953872283276772671691259361658770850296093160521846358721254942690741358694532839318074171256649446729057347970067947 : Int) * 41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 * 2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) = N3.frac (-36394178292042614072206662091867953872283276772671691259361658770850296093160521846358721254942690741358694532839318074171256649446729057347970067947) (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G038082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-36394178292042614072206662091867953872283276772671691259361658770850296093160521846358721254942690741358694532839318074171256649446729057347970067947 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160) * (9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 : Int) = (16218906371251847269673658040706797725567861717094852000296599468959757983725117815710372513074642608546198857477273798205205889693215502486314744426598270238196741 : Int) * 99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) + ((q11EdgeS005G038082F02LogK : Rat) * L2.lo)) = N3.frac (16218906371251847269673658040706797725567861717094852000296599468959757983725117815710372513074642608546198857477273798205205889693215502486314744426598270238196741) (9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-15288599632306367380627315607087124045565842457361403925382082033789967883726780317973866059464317363973928785014901074977421272 : Int) * 2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376 + (1336764986018697779566118400258040001561258554419594043096001003224989265593129212882467695610080011524045648645467204943515749089053561753 : Int) * 41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935) * (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) = (-36394178198469065050897817522239665854220476663383592449990075754130225867411273254839676353169952048653093726156122668988552303400626621114220745237 : Int) * 41708892016790807636334253422883185491893314910688722569866104572007577903402108883944193106670989643614056718694740200753878935 * 2836774528506675499477913742177780713145421741353477000789670935852921304598232733327704624283904579503174176730785156885470922575405105415377125376 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) = N3.frac (-36394178198469065050897817522239665854220476663383592449990075754130225867411273254839676353169952048653093726156122668988552303400626621114220745237) (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (762091375672 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-36394178198469065050897817522239665854220476663383592449990075754130225867411273254839676353169952048653093726156122668988552303400626621114220745237 : Int) * 762091375672 + (1 : Int) * 99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160) * (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) = (-36394178198338782631141808793751314814383488052681059024053757772840340780694408800905651404228881962193267878918830255277510135422841614153516519957 : Int) * 99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 * 762091375672 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) + ((q11EdgeS005G038082F02LogUp - q11EdgeS005G038082F02LogDown) / q11EdgeS005G038082F02LogDown)) = N3.frac (-36394178198338782631141808793751314814383488052681059024053757772840340780694408800905651404228881962193267878918830255277510135422841614153516519957) (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G038082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-36394178198338782631141808793751314814383488052681059024053757772840340780694408800905651404228881962193267878918830255277510135422841614153516519957 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160) * (9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 : Int) = (16218906380188141009122464290669589167041342863232022716600250351761965014741374958131868578948420304789946152806396131707172347306265952302773255288988553447865339 : Int) * 99287108497733642481726980976222324960089760947371695027638482754852245660938145666469661849936660282611096185577480490991482290139178689538199388160 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) + ((q11EdgeS005G038082F02LogUp - q11EdgeS005G038082F02LogDown) / q11EdgeS005G038082F02LogDown)) + ((q11EdgeS005G038082F02LogK : Rat) * L2.hi)) = N3.frac (16218906380188141009122464290669589167041342863232022716600250351761965014741374958131868578948420304789946152806396131707172347306265952302773255288988553447865339) (9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1883338755609 : Int) * 9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 ≤ (16218906371251847269673658040706797725567861717094852000296599468959757983725117815710372513074642608546198857477273798205205889693215502486314744426598270238196741 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (16218906371251847269673658040706797725567861717094852000296599468959757983725117815710372513074642608546198857477273798205205889693215502486314744426598270238196741 : Int) * 1099511627776 < ((1883338755609 : Int)+1) * 9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) + ((q11EdgeS005G038082F02LogK : Rat) * L2.lo))) = N3.frac (1883338755609) 1099511627776 := root129_rdn_cert (1883338755609 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1883338756648 : Int)-1) * 9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 < (16218906380188141009122464290669589167041342863232022716600250351761965014741374958131868578948420304789946152806396131707172347306265952302773255288988553447865339 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (16218906380188141009122464290669589167041342863232022716600250351761965014741374958131868578948420304789946152806396131707172347306265952302773255288988553447865339 : Int) * 1099511627776 ≤ (1883338756648 : Int) * 9468756532452930687115381333944542404183364958512467863811348224148964468091787878653494057649293926488027208860157059764049748433988446191616000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) + ((q11EdgeS005G038082F02LogUp - q11EdgeS005G038082F02LogDown) / q11EdgeS005G038082F02LogDown)) + ((q11EdgeS005G038082F02LogK : Rat) * L2.hi))) = N3.frac (1883338756648) 1099511627776 := root129_rup_cert (1883338756648 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G038082F02LogPositive.lo = N3.frac (1883338755609) (1099511627776) := by simp only [q11EdgeS005G038082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G038082F02LogPositive.hi = N3.frac (235417344581) (137438953472) := by simp only [q11EdgeS005G038082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1883338755609 : Int) * 1099511627776 = (1883338755609 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) + ((q11EdgeS005G038082F02LogK : Rat) * L2.lo))) = q11EdgeS005G038082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1883338756648 : Int) * 137438953472 = (235417344581 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G038082F02LogY * q11EdgeS005G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082F02LogY) * q11EdgeS005G038082F02LogP6) / ((1 : Rat) - (q11EdgeS005G038082F02LogY ^ 2))))) + ((q11EdgeS005G038082F02LogUp - q11EdgeS005G038082F02LogDown) / q11EdgeS005G038082F02LogDown)) + ((q11EdgeS005G038082F02LogK : Rat) * L2.hi))) = q11EdgeS005G038082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G038082F02LogValue : QI := ⟨((1883338755609 : Rat) / 1099511627776), ((235417344581 : Rat) / 137438953472)⟩
theorem q11EdgeS005G038082F02LogValue_exact : logI q11EdgeS005G038082F02LogArgument = q11EdgeS005G038082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082F02LogArgument q11EdgeS005G038082F02LogK q11EdgeS005G038082F02LogPositive q11EdgeS005G038082F02LogValue q11EdgeS005G038082F02LogK_exact q11EdgeS005G038082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F02LogArgument = N3.frac (4720467658877773327478541323976101548117759469321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (4720467658877773327478541323976101548117759469321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F02LogPositive.lo = N3.frac (1883338755609) (1099511627776) := by simp only [q11EdgeS005G038082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082F02LogPositive.hi = N3.frac (235417344581) (137438953472) := by simp only [q11EdgeS005G038082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082F02LogValue.lo = N3.frac (1883338755609) (1099511627776) := by simp only [q11EdgeS005G038082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082F02LogValue.hi = N3.frac (235417344581) (137438953472) := by simp only [q11EdgeS005G038082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1883338755609 : Int) * 1099511627776 = (1883338755609 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082F02LogPositive.lo = q11EdgeS005G038082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (235417344581 : Int) * 137438953472 = (235417344581 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082F02LogPositive.hi = q11EdgeS005G038082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082F02AtanMagnitude : Rat := ((2171273283187424488724861 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082F02AtanReduced : Rat := ((77717363531425000000000 : Rat) / 2171273283187424488724861)
def q11EdgeS005G038082F02AtanRatio : Rat := ((77717363531425000000000 : Rat) / 2171273283187424488724861)
def q11EdgeS005G038082F02AtanDown : Rat := ((39355315401 : Rat) / 1099511627776)
def q11EdgeS005G038082F02AtanUp : Rat := ((19677657701 : Rat) / 549755813888)
def q11EdgeS005G038082F02AtanIndex : Nat := 0
theorem q11EdgeS005G038082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082F02AtanArgument = q11EdgeS005G038082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082F02AtanArgument = N3.frac (2171273283187424488724861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 77717363531425000000000 ≤ (2171273283187424488724861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G038082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G038082F02AtanMagnitude = N3.frac (2171273283187424488724861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2171273283187424488724861 : Int) * 77717363531425000000000 = (2171273283187424488724861 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082F02AtanArgument = q11EdgeS005G038082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G038082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082F02AtanMagnitude = q11EdgeS005G038082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G038082F02AtanMagnitude = N3.frac (2171273283187424488724861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (2171273283187424488724861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (2171273283187424488724861 : Int) = (77717363531425000000000 : Int) * 1 * (2171273283187424488724861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082F02AtanMagnitude) = N3.frac (77717363531425000000000) (2171273283187424488724861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082F02AtanReduced = N3.frac (77717363531425000000000) (2171273283187424488724861) := by simp only [q11EdgeS005G038082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 2171273283187424488724861 = (77717363531425000000000 : Int) * 2171273283187424488724861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082F02AtanMagnitude) = q11EdgeS005G038082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082F02AtanIndex_exact : atIdx q11EdgeS005G038082F02AtanReduced = q11EdgeS005G038082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G038082F02AtanReduced = N3.frac (77717363531425000000000) (2171273283187424488724861) := by simp only [q11EdgeS005G038082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2171273283187424488724861 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (77717363531425000000000 : Int) * 8 < (1 : Int) * 2171273283187424488724861 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082F02AtanIndex]
theorem q11EdgeS005G038082F02AtanRatio_exact : (q11EdgeS005G038082F02AtanReduced - (q11EdgeS005G038082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082F02AtanReduced * ((q11EdgeS005G038082F02AtanIndex : Rat) / 4)) = q11EdgeS005G038082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G038082F02AtanReduced = N3.frac (77717363531425000000000) (2171273283187424488724861) := by simp only [q11EdgeS005G038082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 1 - (0 : Int) * 2171273283187424488724861) * (2171273283187424488724861 : Int) = (77717363531425000000000 : Int) * 2171273283187424488724861 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082F02AtanReduced - ((q11EdgeS005G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (77717363531425000000000) (2171273283187424488724861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2171273283187424488724861 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082F02AtanReduced * ((q11EdgeS005G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082F02AtanReduced * ((q11EdgeS005G038082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (77717363531425000000000 : Int) * 1 * (2171273283187424488724861 : Int) = (77717363531425000000000 : Int) * 2171273283187424488724861 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082F02AtanReduced - ((q11EdgeS005G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F02AtanReduced * ((q11EdgeS005G038082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (77717363531425000000000) (2171273283187424488724861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082F02AtanRatio = N3.frac (77717363531425000000000) (2171273283187424488724861) := by simp only [q11EdgeS005G038082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2171273283187424488724861 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (77717363531425000000000 : Int) * 2171273283187424488724861 = (77717363531425000000000 : Int) * 2171273283187424488724861 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082F02AtanReduced - ((q11EdgeS005G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082F02AtanReduced * ((q11EdgeS005G038082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082F02AtanDown_exact : rdn q11EdgeS005G038082F02AtanRatio = q11EdgeS005G038082F02AtanDown := by
  have hBridge1 : q11EdgeS005G038082F02AtanRatio = N3.frac (77717363531425000000000) (2171273283187424488724861) := by simp only [q11EdgeS005G038082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2171273283187424488724861 : Nat) := by decide +kernel
  have hInt3 : (39355315401 : Int) * 2171273283187424488724861 ≤ (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 < ((39355315401 : Int)+1) * 2171273283187424488724861 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082F02AtanRatio) = N3.frac (39355315401) 1099511627776 := root129_rdn_cert (39355315401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (39355315401 : Int) * 1099511627776 = (39355315401 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082F02AtanRatio) = q11EdgeS005G038082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082F02AtanUp_exact : rup q11EdgeS005G038082F02AtanRatio = q11EdgeS005G038082F02AtanUp := by
  have hBridge1 : q11EdgeS005G038082F02AtanRatio = N3.frac (77717363531425000000000) (2171273283187424488724861) := by simp only [q11EdgeS005G038082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2171273283187424488724861 : Nat) := by decide +kernel
  have hInt3 : ((39355315402 : Int)-1) * 2171273283187424488724861 < (77717363531425000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (77717363531425000000000 : Int) * 1099511627776 ≤ (39355315402 : Int) * 2171273283187424488724861 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082F02AtanRatio) = N3.frac (39355315402) 1099511627776 := root129_rup_cert (39355315402 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082F02AtanUp = N3.frac (19677657701) (549755813888) := by simp only [q11EdgeS005G038082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (39355315402 : Int) * 549755813888 = (19677657701 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082F02AtanRatio) = q11EdgeS005G038082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082F02AtanH0 : Rat := ((993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G038082F02AtanH1 : Rat := ((821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G038082F02AtanH2 : Rat := ((135922848078674003092033067806674066859061943625952406020796040736933313677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G038082F02AtanH3 : Rat := ((16060515092499116646048257775715278731851476979815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G038082F02AtanH4 : Rat := ((13284244448108111231650727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G038082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082F02AtanP1 : Rat := ((1548840850312187790801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G038082F02AtanP2 : Rat := ((2398907979595780906625147258425208940221601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G038082F02AtanP3 : Rat := ((3715526674937821738315960937334191863639491494535466087569292401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G038082F02AtanP4 : Rat := ((5754759494568311582632794329271499839286248660114363539395054197884493052674987003201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G038082F02AtanP5 : Rat := ((8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G038082F02AtanP6 : Rat := ((13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G038082F02AtanH6_exact : hsum (-q11EdgeS005G038082F02AtanDown ^ 2) 6 0 = q11EdgeS005G038082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge8 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (-1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082F02AtanH5_exact : hsum (-q11EdgeS005G038082F02AtanDown ^ 2) 5 1 = q11EdgeS005G038082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge8 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (-1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1548840850312187790801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH6)) = q11EdgeS005G038082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F02AtanDown ^ 2) 5 0 q11EdgeS005G038082F02AtanH6 q11EdgeS005G038082F02AtanH5 q11EdgeS005G038082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6dea1b1b6ef662c : q11EdgeS005G038082F02AtanH4 = N3.frac (13284244448108111231650727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanH4_exact : hsum (-q11EdgeS005G038082F02AtanDown ^ 2) 4 2 = q11EdgeS005G038082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge8 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (-1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F02AtanH4 = N3.frac (13284244448108111231650727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6dea1b1b6ef662c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1548840850312187790801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1548840850312187790801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH5) = N3.frac (-1548840850312187790801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1548840850312187790801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284244448108111231650727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH5)) = N3.frac (13284244448108111231650727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284244448108111231650727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284244448108111231650727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH5)) = q11EdgeS005G038082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F02AtanDown ^ 2) 4 1 q11EdgeS005G038082F02AtanH5 q11EdgeS005G038082F02AtanH4 q11EdgeS005G038082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c5f2fb2e35fbebe3 : q11EdgeS005G038082F02AtanH3 = N3.frac (16060515092499116646048257775715278731851476979815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanH3_exact : hsum (-q11EdgeS005G038082F02AtanDown ^ 2) 3 3 = q11EdgeS005G038082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge8 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (-1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F02AtanH3 = N3.frac (16060515092499116646048257775715278731851476979815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5f2fb2e35fbebe3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F02AtanH4 = N3.frac (13284244448108111231650727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6dea1b1b6ef662c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1548840850312187790801 : Int) * (13284244448108111231650727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2286131162973636313182197737690640623397284703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH4) = N3.frac (-2286131162973636313182197737690640623397284703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2286131162973636313182197737690640623397284703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16060515092499116646048257775715278731851476979815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH4)) = N3.frac (16060515092499116646048257775715278731851476979815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16060515092499116646048257775715278731851476979815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16060515092499116646048257775715278731851476979815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH4)) = q11EdgeS005G038082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F02AtanDown ^ 2) 3 2 q11EdgeS005G038082F02AtanH4 q11EdgeS005G038082F02AtanH3 q11EdgeS005G038082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4386d6cd72a54872 : q11EdgeS005G038082F02AtanH2 = N3.frac (135922848078674003092033067806674066859061943625952406020796040736933313677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanH2_exact : hsum (-q11EdgeS005G038082F02AtanDown ^ 2) 2 4 = q11EdgeS005G038082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge8 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (-1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F02AtanH2 = N3.frac (135922848078674003092033067806674066859061943625952406020796040736933313677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4386d6cd72a54872
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F02AtanH3 = N3.frac (16060515092499116646048257775715278731851476979815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c5f2fb2e35fbebe3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1548840850312187790801 : Int) * (16060515092499116646048257775715278731851476979815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-24875181852318057176167950106131771930863286694050750913527352519681815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH3) = N3.frac (-24875181852318057176167950106131771930863286694050750913527352519681815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-24875181852318057176167950106131771930863286694050750913527352519681815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135922848078674003092033067806674066859061943625952406020796040736933313677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH3)) = N3.frac (135922848078674003092033067806674066859061943625952406020796040736933313677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135922848078674003092033067806674066859061943625952406020796040736933313677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135922848078674003092033067806674066859061943625952406020796040736933313677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH3)) = q11EdgeS005G038082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F02AtanDown ^ 2) 2 3 q11EdgeS005G038082F02AtanH3 q11EdgeS005G038082F02AtanH2 q11EdgeS005G038082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a24f8391baab0df4 : q11EdgeS005G038082F02AtanH1 = N3.frac (821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanH1_exact : hsum (-q11EdgeS005G038082F02AtanDown ^ 2) 1 5 = q11EdgeS005G038082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge8 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (-1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F02AtanH1 = N3.frac (821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a24f8391baab0df4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F02AtanH2 = N3.frac (135922848078674003092033067806674066859061943625952406020796040736933313677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4386d6cd72a54872
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1548840850312187790801 : Int) * (135922848078674003092033067806674066859061943625952406020796040736933313677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-210522859595027763483028309436569543909150542464460923808594142536829307169872116654482988085277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH2) = N3.frac (-210522859595027763483028309436569543909150542464460923808594142536829307169872116654482988085277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-210522859595027763483028309436569543909150542464460923808594142536829307169872116654482988085277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH2)) = N3.frac (821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH2)) = q11EdgeS005G038082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F02AtanDown ^ 2) 1 4 q11EdgeS005G038082F02AtanH2 q11EdgeS005G038082F02AtanH1 q11EdgeS005G038082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06c64a6301d794bc : q11EdgeS005G038082F02AtanH0 = N3.frac (993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanH0_exact : hsum (-q11EdgeS005G038082F02AtanDown ^ 2) 0 6 = q11EdgeS005G038082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge8 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (-1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082F02AtanH0 = N3.frac (993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06c64a6301d794bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082F02AtanH1 = N3.frac (821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a24f8391baab0df4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1548840850312187790801 : Int) * (821723440250765298431634271946967855490313789479917933658185236583944106504036995408876954506325929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-424239610639817187811546677539466073903805573433626276963129801917218938516726074332430081582553419460390174451257993043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH1) = N3.frac (-424239610639817187811546677539466073903805573433626276963129801917218938516726074332430081582553419460390174451257993043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-424239610639817187811546677539466073903805573433626276963129801917218938516726074332430081582553419460390174451257993043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH1)) = N3.frac (993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082F02AtanDown ^ 2)) * q11EdgeS005G038082F02AtanH1)) = q11EdgeS005G038082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082F02AtanDown ^ 2) 0 5 q11EdgeS005G038082F02AtanH1 q11EdgeS005G038082F02AtanH0 q11EdgeS005G038082F02AtanH1_exact hBridge33
theorem q11EdgeS005G038082F02AtanP0_exact : (q11EdgeS005G038082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G038082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e67b40780543cd6f : q11EdgeS005G038082F02AtanP1 = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanP1_exact : (q11EdgeS005G038082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G038082F02AtanP1 = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e67b40780543cd6f
  have hBridge2 : q11EdgeS005G038082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge10 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1548840850312187790801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F02AtanP0 * (q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1548840850312187790801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1548840850312187790801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F02AtanP0 * (q11EdgeS005G038082F02AtanDown ^ 2)) = q11EdgeS005G038082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02AtanDown ^ 2) 0 q11EdgeS005G038082F02AtanP0 q11EdgeS005G038082F02AtanP1 q11EdgeS005G038082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e56e3bfe4ebc5aa1 : q11EdgeS005G038082F02AtanP2 = N3.frac (2398907979595780906625147258425208940221601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanP2_exact : (q11EdgeS005G038082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G038082F02AtanP2 = N3.frac (2398907979595780906625147258425208940221601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e56e3bfe4ebc5aa1
  have hBridge2 : q11EdgeS005G038082F02AtanP1 = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e67b40780543cd6f
  have hBridge3 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge10 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1548840850312187790801 : Int) * (1548840850312187790801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2398907979595780906625147258425208940221601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F02AtanP1 * (q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (2398907979595780906625147258425208940221601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2398907979595780906625147258425208940221601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2398907979595780906625147258425208940221601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F02AtanP1 * (q11EdgeS005G038082F02AtanDown ^ 2)) = q11EdgeS005G038082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02AtanDown ^ 2) 1 q11EdgeS005G038082F02AtanP1 q11EdgeS005G038082F02AtanP2 q11EdgeS005G038082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4fd6d81eb2483390 : q11EdgeS005G038082F02AtanP3 = N3.frac (3715526674937821738315960937334191863639491494535466087569292401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanP3_exact : (q11EdgeS005G038082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G038082F02AtanP3 = N3.frac (3715526674937821738315960937334191863639491494535466087569292401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fd6d81eb2483390
  have hBridge2 : q11EdgeS005G038082F02AtanP2 = N3.frac (2398907979595780906625147258425208940221601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e56e3bfe4ebc5aa1
  have hBridge3 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge10 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2398907979595780906625147258425208940221601 : Int) * (1548840850312187790801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3715526674937821738315960937334191863639491494535466087569292401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F02AtanP2 * (q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (3715526674937821738315960937334191863639491494535466087569292401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3715526674937821738315960937334191863639491494535466087569292401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3715526674937821738315960937334191863639491494535466087569292401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F02AtanP2 * (q11EdgeS005G038082F02AtanDown ^ 2)) = q11EdgeS005G038082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02AtanDown ^ 2) 2 q11EdgeS005G038082F02AtanP2 q11EdgeS005G038082F02AtanP3 q11EdgeS005G038082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c5dd902a88b521c : q11EdgeS005G038082F02AtanP4 = N3.frac (5754759494568311582632794329271499839286248660114363539395054197884493052674987003201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanP4_exact : (q11EdgeS005G038082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G038082F02AtanP4 = N3.frac (5754759494568311582632794329271499839286248660114363539395054197884493052674987003201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c5dd902a88b521c
  have hBridge2 : q11EdgeS005G038082F02AtanP3 = N3.frac (3715526674937821738315960937334191863639491494535466087569292401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fd6d81eb2483390
  have hBridge3 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge10 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3715526674937821738315960937334191863639491494535466087569292401 : Int) * (1548840850312187790801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5754759494568311582632794329271499839286248660114363539395054197884493052674987003201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F02AtanP3 * (q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (5754759494568311582632794329271499839286248660114363539395054197884493052674987003201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5754759494568311582632794329271499839286248660114363539395054197884493052674987003201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5754759494568311582632794329271499839286248660114363539395054197884493052674987003201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F02AtanP3 * (q11EdgeS005G038082F02AtanDown ^ 2)) = q11EdgeS005G038082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02AtanDown ^ 2) 3 q11EdgeS005G038082F02AtanP3 q11EdgeS005G038082F02AtanP4 q11EdgeS005G038082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_74abca461f03e6e2 : q11EdgeS005G038082F02AtanP5 = N3.frac (8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanP5_exact : (q11EdgeS005G038082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G038082F02AtanP5 = N3.frac (8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74abca461f03e6e2
  have hBridge2 : q11EdgeS005G038082F02AtanP4 = N3.frac (5754759494568311582632794329271499839286248660114363539395054197884493052674987003201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c5dd902a88b521c
  have hBridge3 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge10 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5754759494568311582632794329271499839286248660114363539395054197884493052674987003201 : Int) * (1548840850312187790801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F02AtanP4 * (q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F02AtanP4 * (q11EdgeS005G038082F02AtanDown ^ 2)) = q11EdgeS005G038082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02AtanDown ^ 2) 4 q11EdgeS005G038082F02AtanP4 q11EdgeS005G038082F02AtanP5 q11EdgeS005G038082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_323f00a40b4f4b37 : q11EdgeS005G038082F02AtanP6 = N3.frac (13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanP6_exact : (q11EdgeS005G038082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G038082F02AtanP6 = N3.frac (13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_323f00a40b4f4b37
  have hBridge2 : q11EdgeS005G038082F02AtanP5 = N3.frac (8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_74abca461f03e6e2
  have hBridge3 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39355315401 : Int) * (39355315401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1548840850312187790801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082F02AtanDown ^ 2) = (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanDown) := pow_two q11EdgeS005G038082F02AtanDown
  have hBridge10 : (q11EdgeS005G038082F02AtanDown ^ 2) = N3.frac (1548840850312187790801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8913206588909319747910182958986801712723646870601492439425493707019411523547442617667226276850707705354001 : Int) * (1548840850312187790801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082F02AtanP5 * (q11EdgeS005G038082F02AtanDown ^ 2)) = N3.frac (13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082F02AtanP5 * (q11EdgeS005G038082F02AtanDown ^ 2)) = q11EdgeS005G038082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082F02AtanDown ^ 2) 5 q11EdgeS005G038082F02AtanP5 q11EdgeS005G038082F02AtanP6 q11EdgeS005G038082F02AtanP5_exact hBridge19
def q11EdgeS005G038082F02AtanSeries : QI := ⟨((614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Rat) / (5005 * 2 ^ 520)), ((614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G038082F02AtanShifted : QI := ⟨((614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Rat) / (5005 * 2 ^ 520)), ((614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G038082F02AtanPositive : QI := ⟨((502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923 : Rat) / (95462799072265625 * 2 ^ 520)), ((502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G038082F02AtanValue : QI := ⟨((1687770304833 : Rat) / 1099511627776), ((1687770304835 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c6ab376155aa8c53 : q11EdgeS005G038082F02AtanSeries.lo = N3.frac (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26d1a9f25315c73c : q11EdgeS005G038082F02AtanSeries.hi = N3.frac (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanSeries_exact : atser q11EdgeS005G038082F02AtanRatio = q11EdgeS005G038082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082F02AtanRatio q11EdgeS005G038082F02AtanDown q11EdgeS005G038082F02AtanUp q11EdgeS005G038082F02AtanH0 q11EdgeS005G038082F02AtanP6 q11EdgeS005G038082F02AtanSeries
    q11EdgeS005G038082F02AtanDown_exact q11EdgeS005G038082F02AtanUp_exact q11EdgeS005G038082F02AtanH0_exact q11EdgeS005G038082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F02AtanDown = N3.frac (39355315401) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082F02AtanUp = N3.frac (19677657701) (549755813888) := by simp only [q11EdgeS005G038082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082F02AtanH0 = N3.frac (993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06c64a6301d794bc
  have hBridge7 : q11EdgeS005G038082F02AtanP6 = N3.frac (13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_323f00a40b4f4b37
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39355315401 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (39355315401 : Int) * (993741963452819989829717334543620105543032924665817426162840722466232115537967133858081030931270511683362331035056526956717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (39109028398894745682626137983641201645970969128350717330120625818785271479072169343356764944915387740949379982047220406245256210498517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanH0) = N3.frac (39109028398894745682626137983641201645970969128350717330120625818785271479072169343356764944915387740949379982047220406245256210498517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39355315401 : Int) * (13805138472174505645219511018072435358054155850174093930313492223567345504664134069233289465102633309013439305968703611836344801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (543305578726906931978868863995235304580405669122410767386887201264253687700396512867225677147844716711872200034168872478907226438341580201 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanP6) = N3.frac (543305578726906931978868863995235304580405669122410767386887201264253687700396512867225677147844716711872200034168872478907226438341580201) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (543305578726906931978868863995235304580405669122410767386887201264253687700396512867225677147844716711872200034168872478907226438341580201 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (543305578726906931978868863995235304580405669122410767386887201264253687700396512867225677147844716711872200034168872478907226438341580201 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanP6) / (13 : Rat)) = N3.frac (543305578726906931978868863995235304580405669122410767386887201264253687700396512867225677147844716711872200034168872478907226438341580201) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((39109028398894745682626137983641201645970969128350717330120625818785271479072169343356764944915387740949379982047220406245256210498517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (543305578726906931978868863995235304580405669122410767386887201264253687700396512867225677147844716711872200034168872478907226438341580201 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanH0) - ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanP6) / (13 : Rat))) = N3.frac (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((39109028398894745682626137983641201645970969128350717330120625818785271479072169343356764944915387740949379982047220406245256210498517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (543305578726906931978868863995235304580405669122410767386887201264253687700396512867225677147844716711872200034168872478907226438341580201 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (614638884749053306787174385710821045207164305044425007301130258901428416720440466332360287102252750676526635537372711093783399493350219104825189040080972010281 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanH0) + ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanP6) / (13 : Rat))) = N3.frac (614638884749053306787174385710821045207164305044425007301130258901428416720440466332360287102252750676526635537372711093783399493350219104825189040080972010281) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((19677657701 : Int) * 1099511627776 - (39355315401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082F02AtanUp - q11EdgeS005G038082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((614638884749053306787174385710821045207164305044425007301130258901428416720440466332360287102252750676526635537372711093783399493350219104825189040080972010281 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanH0) + ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F02AtanUp - q11EdgeS005G038082F02AtanDown)) = N3.frac (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082F02AtanSeries.lo = N3.frac (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6ab376155aa8c53
  have hBridge52 : q11EdgeS005G038082F02AtanSeries.hi = N3.frac (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26d1a9f25315c73c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanH0) - ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanP6) / (13 : Rat))) = q11EdgeS005G038082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanH0) + ((q11EdgeS005G038082F02AtanDown * q11EdgeS005G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G038082F02AtanUp - q11EdgeS005G038082F02AtanDown)) = q11EdgeS005G038082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48f67cc65c7cd962 : q11EdgeS005G038082F02AtanShifted.lo = N3.frac (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3716289a95e31c4e : q11EdgeS005G038082F02AtanShifted.hi = N3.frac (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanShifted_exact : atanS q11EdgeS005G038082F02AtanReduced = q11EdgeS005G038082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082F02AtanReduced q11EdgeS005G038082F02AtanRatio q11EdgeS005G038082F02AtanIndex q11EdgeS005G038082F02AtanSeries q11EdgeS005G038082F02AtanShifted
    q11EdgeS005G038082F02AtanIndex_exact q11EdgeS005G038082F02AtanRatio_exact q11EdgeS005G038082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F02AtanSeries.lo = N3.frac (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6ab376155aa8c53
  have hBridge5 : q11EdgeS005G038082F02AtanSeries.hi = N3.frac (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26d1a9f25315c73c
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082F02AtanSeries.lo) = N3.frac (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082F02AtanSeries.hi) = N3.frac (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082F02AtanShifted.lo = N3.frac (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48f67cc65c7cd962
  have hBridge17 : q11EdgeS005G038082F02AtanShifted.hi = N3.frac (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3716289a95e31c4e
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082F02AtanSeries.lo) = q11EdgeS005G038082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082F02AtanSeries.hi) = q11EdgeS005G038082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_106d31908d834978 : q11EdgeS005G038082F02AtanPositive.lo = N3.frac (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfa417614c36da97 : q11EdgeS005G038082F02AtanPositive.hi = N3.frac (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082F02AtanPositive_exact : atanP q11EdgeS005G038082F02AtanMagnitude = q11EdgeS005G038082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082F02AtanMagnitude q11EdgeS005G038082F02AtanReduced q11EdgeS005G038082F02AtanShifted q11EdgeS005G038082F02AtanPositive
    q11EdgeS005G038082F02AtanReduced_exact q11EdgeS005G038082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F02AtanMagnitude = N3.frac (2171273283187424488724861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (2171273283187424488724861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082F02AtanShifted.lo = N3.frac (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48f67cc65c7cd962
  have hBridge24 : q11EdgeS005G038082F02AtanShifted.hi = N3.frac (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3716289a95e31c4e
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (614638884764677658281505926828885939342279102404696741005168439511478497303365451885153214030954882722359412853027644884046039640941936223100026908038954341161 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F02AtanShifted.hi) = N3.frac (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (614638884749053306368829090091102707583435279768093822774217893677172125832537321358884947572947435768762864133532279225641805467040187296066624682557955255511 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F02AtanShifted.lo) = N3.frac (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082F02AtanPositive.lo = N3.frac (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_106d31908d834978
  have hBridge46 : q11EdgeS005G038082F02AtanPositive.hi = N3.frac (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfa417614c36da97
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082F02AtanShifted.hi) = q11EdgeS005G038082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082F02AtanShifted.lo) = q11EdgeS005G038082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082F02AtanValue_exact : atanI q11EdgeS005G038082F02AtanArgument = q11EdgeS005G038082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082F02AtanArgument q11EdgeS005G038082F02AtanMagnitude q11EdgeS005G038082F02AtanPositive q11EdgeS005G038082F02AtanValue
    q11EdgeS005G038082F02AtanMagnitude_exact q11EdgeS005G038082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F02AtanArgument = N3.frac (2171273283187424488724861) (77717363531425000000000) := by simp only [q11EdgeS005G038082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 77717363531425000000000 ≤ (2171273283187424488724861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G038082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082F02AtanPositive.lo = N3.frac (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_106d31908d834978
  have hBridge10 : q11EdgeS005G038082F02AtanPositive.hi = N3.frac (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfa417614c36da97
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1687770304833 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 202452865785847600623656219642960823297355710752863521362879334139902380075466936444836173870177733306511857045487864048613075036508123073677594970885093368901416527748661248 rfl
  have hInt13 : (502973870933829077326244358863546386442506276239548932297157449625073232809561598319775977613396065712449183314213221357741018383302822093387375314267753702018609432497124923 : Int) * 1099511627776 < ((1687770304833 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125213534064556200564664069009481851839530158056047264064398131806520612944640986498979162371645272824291900035680899059409572343735004770960590640811444231098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS005G038082F02AtanPositive.lo) = N3.frac (1687770304833) 1099511627776 := root129_rdn_cert (1687770304833 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1687770304835 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 202452876360549417953587563163086169937907809974123453078762043514923474223384256191316914840387711293577449979684998620916199721857120397378608899358253247319828135344603135 rfl
  have hInt17 : (502973870934127088190474946202187886645020063630927503823914391516311435484539403544372523319959454886067119948720816720929907968229191820774286536731885125803911261434513861 : Int) * 1099511627776 ≤ (1687770304835 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 125213523489854383234732725489356505198978058834787332348515422431499518796723666752498421401435294837226307101483764487106447658386007447259576712338284352680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS005G038082F02AtanPositive.hi) = N3.frac (1687770304835) 1099511627776 := root129_rup_cert (1687770304835 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G038082F02AtanValue.lo = N3.frac (1687770304833) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G038082F02AtanValue.hi = N3.frac (1687770304835) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1687770304833 : Int) * 1099511627776 = (1687770304833 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G038082F02AtanPositive.lo) = q11EdgeS005G038082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1687770304835 : Int) * 1099511627776 = (1687770304835 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G038082F02AtanPositive.hi) = q11EdgeS005G038082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G038082F02 : EV := ⟨⟨((-229281124467 : Rat) / 1099511627776), ((-229281123243 : Rat) / 1099511627776)⟩, ⟨((1883338755609 : Rat) / 2199023255552), ((235417344581 : Rat) / 274877906944)⟩, ⟨((1687770304833 : Rat) / 1099511627776), ((1687770304835 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G038082F02AtU_exact : edge q11EdgeS005G038082F02U q11EdgeS005G038082Y = q11EdgeS005G038082F02 := by
  refine q11Edge082_exact q11EdgeS005G038082F02U q11EdgeS005G038082Y q11EdgeS005G038082F02LogArgument q11EdgeS005G038082F02AtanArgument q11EdgeS005G038082F02LogValue q11EdgeS005G038082F02AtanValue q11EdgeS005G038082F02
    q11EdgeS005G038082F02LogArgument_exact q11EdgeS005G038082F02AtanArgument_exact q11EdgeS005G038082F02LogValue_exact q11EdgeS005G038082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082F02U = N3.frac (2171273283187424488724861) (922664708991158604445000) := by simp only [q11EdgeS005G038082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (922664708991158604445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 922664708991158604445000 ≤ (2171273283187424488724861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G038082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082F02LogValue.lo = N3.frac (1883338755609) (1099511627776) := by simp only [q11EdgeS005G038082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082F02LogValue.hi = N3.frac (235417344581) (137438953472) := by simp only [q11EdgeS005G038082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1883338755609 : Int) * (2199023255552 : Int) = (1883338755609 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.lo) = N3.frac (1883338755609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (235417344581 : Int) * (274877906944 : Int) = (235417344581 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.hi) = N3.frac (235417344581) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082F02AtanValue.lo = N3.frac (1687770304833) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082F02AtanValue.hi = N3.frac (1687770304835) (1099511627776) := by simp only [q11EdgeS005G038082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1883338755609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-315684499943 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.lo) - (1 : Rat)) = N3.frac (-315684499943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2171273283187424488724861 : Int) * (-315684499943 : Int) * (2028961152148676279931020918128640000 : Int) = (-685437320642617928869180186497182923 : Int) * 922664708991158604445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.lo) - (1 : Rat))) = N3.frac (-685437320642617928869180186497182923) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (1687770304833 : Int) * (3170251800232306687392220184576 : Int) = (409903307307032030077740703125 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082F02AtanValue.lo) = N3.frac (409903307307032030077740703125) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2028961152148676279931020918128640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-685437320642617928869180186497182923 : Int) * 3170251800232306687392220184576 + (409903307307032030077740703125 : Int) * 2028961152148676279931020918128640000) * (2028961152148676279931020918128640000 : Int) = (-423099203966117429619426136497182923 : Int) * 2028961152148676279931020918128640000 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F02AtanValue.lo)) = N3.frac (-423099203966117429619426136497182923) (2028961152148676279931020918128640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((235417344581 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-39460562363 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.hi) - (1 : Rat)) = N3.frac (-39460562363) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (253620144018584534991377614766080000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2171273283187424488724861 : Int) * (-39460562363 : Int) * (253620144018584534991377614766080000 : Int) = (-85679664798333123454680767839006543 : Int) * 922664708991158604445000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.hi) - (1 : Rat))) = N3.frac (-85679664798333123454680767839006543) (253620144018584534991377614766080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (1687770304835 : Int) * (3170251800232306687392220184576 : Int) = (409903307307517763599812109375 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082F02AtanValue.hi) = N3.frac (409903307307517763599812109375) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (253620144018584534991377614766080000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (253620144018584534991377614766080000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-85679664798333123454680767839006543 : Int) * 3170251800232306687392220184576 + (409903307307517763599812109375 : Int) * 253620144018584534991377614766080000) * (253620144018584534991377614766080000 : Int) = (-52887400213731702366695799089006543 : Int) * 253620144018584534991377614766080000 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F02AtanValue.hi)) = N3.frac (-52887400213731702366695799089006543) (253620144018584534991377614766080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2028961152148676279931020918128640000 : Nat) := by decide +kernel
  have hInt79 : (-229281124467 : Int) * 2028961152148676279931020918128640000 ≤ (-423099203966117429619426136497182923 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-423099203966117429619426136497182923 : Int) * 1099511627776 < ((-229281124467 : Int)+1) * 2028961152148676279931020918128640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F02AtanValue.lo))) = N3.frac (-229281124467) 1099511627776 := root129_rdn_cert (-229281124467 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (253620144018584534991377614766080000 : Nat) := by decide +kernel
  have hInt83 : ((-229281123243 : Int)-1) * 253620144018584534991377614766080000 < (-52887400213731702366695799089006543 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-52887400213731702366695799089006543 : Int) * 1099511627776 ≤ (-229281123243 : Int) * 253620144018584534991377614766080000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F02AtanValue.hi))) = N3.frac (-229281123243) 1099511627776 := root129_rup_cert (-229281123243 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082F02.g.lo = N3.frac (-229281124467) (1099511627776) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-229281124467 : Int) * 1099511627776 = (-229281124467 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F02AtanValue.lo))) = q11EdgeS005G038082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082F02.g.hi = N3.frac (-229281123243) (1099511627776) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-229281123243 : Int) * 1099511627776 = (-229281123243 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082F02AtanValue.hi))) = q11EdgeS005G038082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082F02.l.lo = N3.frac (1883338755609) (2199023255552) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1883338755609 : Int) * 2199023255552 = (1883338755609 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.lo) = q11EdgeS005G038082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082F02.l.hi = N3.frac (235417344581) (274877906944) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (235417344581 : Int) * 274877906944 = (235417344581 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082F02LogValue.hi) = q11EdgeS005G038082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082F02.a.lo = N3.frac (1687770304833) (1099511627776) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1687770304833 : Int) * 1099511627776 = (1687770304833 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082F02AtanValue.lo = q11EdgeS005G038082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082F02.a.hi = N3.frac (1687770304835) (1099511627776) := by simp only [q11EdgeS005G038082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1687770304835 : Int) * 1099511627776 = (1687770304835 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082F02AtanValue.hi = q11EdgeS005G038082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082F02_exact : edge (q11EdgeS005G038082X + frequencyEdge 2) q11EdgeS005G038082Y = q11EdgeS005G038082F02 := by
  rw [q11EdgeS005G038082F02U_exact]
  exact q11EdgeS005G038082F02AtU_exact

end Li2Lean.P0.Q11Data
end
