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

def q11EdgeS005G038082P05U : Rat := ((-471360054828867900638507 : Rat) / 461332354495579302222500)
def q11EdgeS005G038082P05LogArgument : Rat := ((223690298436842270631429217363891912858291189049 : Rat) / 212827541304434848421565558321339993439506250000)
def q11EdgeS005G038082P05AtanArgument : Rat := ((-471360054828867900638507 : Rat) / 38858681765712500000000)
theorem q11EdgeS005G038082P05U_exact : q11EdgeS005G038082X - pinnedEdge 5 = q11EdgeS005G038082P05U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (28 : Int) * 922664708991158604445000) * (461332354495579302222500 : Int) = (-471360054828867900638507 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 5) = N3.frac (-471360054828867900638507) (461332354495579302222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P05U = N3.frac (-471360054828867900638507) (461332354495579302222500) := by simp only [q11EdgeS005G038082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-471360054828867900638507 : Int) * 461332354495579302222500 = (-471360054828867900638507 : Int) * 461332354495579302222500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 5) = q11EdgeS005G038082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P05LogArgument_exact : q11EdgeS005G038082P05U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P05LogArgument := by
  have hBridge1 : q11EdgeS005G038082P05U = N3.frac (-471360054828867900638507) (461332354495579302222500) := by simp only [q11EdgeS005G038082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-471360054828867900638507 : Int) * (-471360054828867900638507 : Int) * (212827541304434848421565558321339993439506250000 : Int) = (222180301288273353494688584707641912858291189049 : Int) * 461332354495579302222500 * 461332354495579302222500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P05U * q11EdgeS005G038082P05U) = N3.frac (222180301288273353494688584707641912858291189049) (212827541304434848421565558321339993439506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05U ^ 2) = (q11EdgeS005G038082P05U * q11EdgeS005G038082P05U) := pow_two q11EdgeS005G038082P05U
  have hBridge8 : (q11EdgeS005G038082P05U ^ 2) = N3.frac (222180301288273353494688584707641912858291189049) (212827541304434848421565558321339993439506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((222180301288273353494688584707641912858291189049 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 212827541304434848421565558321339993439506250000) * (212827541304434848421565558321339993439506250000 : Int) = (223690298436842270631429217363891912858291189049 : Int) * 212827541304434848421565558321339993439506250000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P05U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P05LogArgument = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (223690298436842270631429217363891912858291189049 : Int) * 212827541304434848421565558321339993439506250000 = (223690298436842270631429217363891912858291189049 : Int) * 212827541304434848421565558321339993439506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P05U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P05AtanArgument_exact : q11EdgeS005G038082P05U / q11EdgeS005G038082Y = q11EdgeS005G038082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P05U = N3.frac (-471360054828867900638507) (461332354495579302222500) := by simp only [q11EdgeS005G038082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-471360054828867900638507 : Int) * 184532941798231720889 * (38858681765712500000000 : Int) = (-471360054828867900638507 : Int) * 461332354495579302222500 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P05U / q11EdgeS005G038082Y) = N3.frac (-471360054828867900638507) (38858681765712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P05AtanArgument = N3.frac (-471360054828867900638507) (38858681765712500000000) := by simp only [q11EdgeS005G038082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-471360054828867900638507 : Int) * 38858681765712500000000 = (-471360054828867900638507 : Int) * 38858681765712500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P05U / q11EdgeS005G038082Y) = q11EdgeS005G038082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P05LogK : Int := 0
def q11EdgeS005G038082P05LogDown : Rat := ((1155630904931 : Rat) / 1099511627776)
def q11EdgeS005G038082P05LogUp : Rat := ((288907726233 : Rat) / 274877906944)
def q11EdgeS005G038082P05LogY : Rat := ((56119277155 : Rat) / 2255142532707)
theorem q11EdgeS005G038082P05LogK_exact : logRed q11EdgeS005G038082P05LogArgument = q11EdgeS005G038082P05LogK := by
  have hBridge1 : q11EdgeS005G038082P05LogArgument = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (212827541304434848421565558321339993439506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (63614169904432165993924847244121210928213783449 : Int) * 223690298436842270631429217363891912858291189049 + (-66861048920259750893828324772844693406217499153 : Int) * 212827541304434848421565558321339993439506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P05LogArgument.num = (223690298436842270631429217363891912858291189049 : Int) ∧ q11EdgeS005G038082P05LogArgument.den = (212827541304434848421565558321339993439506250000 : Nat) := N3.canonical hInt2 (63614169904432165993924847244121210928213783449) (-66861048920259750893828324772844693406217499153) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 157 ≤ 223690298436842270631429217363891912858291189049 := by decide +kernel
  have hInt6 : (223690298436842270631429217363891912858291189049 : Nat) < 2 ^ (157 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 223690298436842270631429217363891912858291189049 = 157 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 157 ≤ 212827541304434848421565558321339993439506250000 := by decide +kernel
  have hInt9 : (212827541304434848421565558321339993439506250000 : Nat) < 2 ^ (157 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 212827541304434848421565558321339993439506250000 = 157 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (223690298436842270631429217363891912858291189049 : Int) * 1 * (212827541304434848421565558321339993439506250000 : Int) = (223690298436842270631429217363891912858291189049 : Int) * 212827541304434848421565558321339993439506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P05LogArgument / pow2z (0 : Int)) = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (212827541304434848421565558321339993439506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (223690298436842270631429217363891912858291189049 : Int) * 3 ≤ (4 : Int) * 212827541304434848421565558321339993439506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G038082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (212827541304434848421565558321339993439506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 212827541304434848421565558321339993439506250000 ≤ (223690298436842270631429217363891912858291189049 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G038082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (157 : Int) - 157 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 223690298436842270631429217363891912858291189049 : Int) - (Nat.log2 212827541304434848421565558321339993439506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G038082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G038082P05LogDown_exact : rdn (q11EdgeS005G038082P05LogArgument / pow2z q11EdgeS005G038082P05LogK) = q11EdgeS005G038082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogArgument = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (223690298436842270631429217363891912858291189049 : Int) * 1 * (212827541304434848421565558321339993439506250000 : Int) = (223690298436842270631429217363891912858291189049 : Int) * 212827541304434848421565558321339993439506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P05LogArgument / pow2z q11EdgeS005G038082P05LogK) = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (212827541304434848421565558321339993439506250000 : Nat) := by decide +kernel
  have hInt17 : (1155630904931 : Int) * 212827541304434848421565558321339993439506250000 ≤ (223690298436842270631429217363891912858291189049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (223690298436842270631429217363891912858291189049 : Int) * 1099511627776 < ((1155630904931 : Int)+1) * 212827541304434848421565558321339993439506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G038082P05LogArgument / pow2z q11EdgeS005G038082P05LogK)) = N3.frac (1155630904931) 1099511627776 := root129_rdn_cert (1155630904931 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P05LogDown = N3.frac (1155630904931) (1099511627776) := by simp only [q11EdgeS005G038082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155630904931 : Int) * 1099511627776 = (1155630904931 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G038082P05LogArgument / pow2z q11EdgeS005G038082P05LogK)) = q11EdgeS005G038082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P05LogUp_exact : rup (q11EdgeS005G038082P05LogArgument / pow2z q11EdgeS005G038082P05LogK) = q11EdgeS005G038082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G038082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G038082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogArgument = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (223690298436842270631429217363891912858291189049 : Int) * 1 * (212827541304434848421565558321339993439506250000 : Int) = (223690298436842270631429217363891912858291189049 : Int) * 212827541304434848421565558321339993439506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P05LogArgument / pow2z q11EdgeS005G038082P05LogK) = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (212827541304434848421565558321339993439506250000 : Nat) := by decide +kernel
  have hInt17 : ((1155630904932 : Int)-1) * 212827541304434848421565558321339993439506250000 < (223690298436842270631429217363891912858291189049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (223690298436842270631429217363891912858291189049 : Int) * 1099511627776 ≤ (1155630904932 : Int) * 212827541304434848421565558321339993439506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G038082P05LogArgument / pow2z q11EdgeS005G038082P05LogK)) = N3.frac (1155630904932) 1099511627776 := root129_rup_cert (1155630904932 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G038082P05LogUp = N3.frac (288907726233) (274877906944) := by simp only [q11EdgeS005G038082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155630904932 : Int) * 274877906944 = (288907726233 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G038082P05LogArgument / pow2z q11EdgeS005G038082P05LogK)) = q11EdgeS005G038082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G038082P05LogY_exact : logCoordinate q11EdgeS005G038082P05LogDown = q11EdgeS005G038082P05LogY := by
  have hBridge1 : q11EdgeS005G038082P05LogDown = N3.frac (1155630904931) (1099511627776) := by simp only [q11EdgeS005G038082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1155630904931 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56119277155 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P05LogDown - (1 : Rat)) = N3.frac (56119277155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1155630904931 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255142532707 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P05LogDown + (1 : Rat)) = N3.frac (2255142532707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56119277155 : Int) * 1099511627776 * (2255142532707 : Int) = (56119277155 : Int) * 1099511627776 * (2255142532707 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P05LogDown - (1 : Rat)) / (q11EdgeS005G038082P05LogDown + (1 : Rat))) = N3.frac (56119277155) (2255142532707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P05LogDown = ((q11EdgeS005G038082P05LogDown - (1 : Rat)) / (q11EdgeS005G038082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P05LogDown = N3.frac (56119277155) (2255142532707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56119277155 : Int) * 2255142532707 = (56119277155 : Int) * 2255142532707 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P05LogDown = q11EdgeS005G038082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P05LogH0 : Rat := ((262011501964856539859322880003758423126639332356483551788168942660364044174237552846399581141763184439415892578787318577713148 : Rat) / 261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173)
def q11EdgeS005G038082P05LogH1 : Rat := ((17176032197830233064476848491866073734261472525028832432456630759895670164163399453154853140406996399 : Rat) / 51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277)
def q11EdgeS005G038082P05LogH2 : Rat := ((10132738932799260081544049420758941619501352751764119834834698282299603639648 : Rat) / 50641283622062780750985925560502735651588505911766484546341547234039670403865)
def q11EdgeS005G038082P05LogH3 : Rat := ((284641292391579971892473121801865878060579945307111 : Rat) / 1991529340380238708449576173148911643056169159763677)
def q11EdgeS005G038082P05LogH4 : Rat := ((6218965625609018395141396 : Rat) / 55942346271065568212226339)
def q11EdgeS005G038082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P05LogP1 : Rat := ((3149373268399704894025 : Rat) / 5085667842824142564747849)
def q11EdgeS005G038082P05LogP2 : Rat := ((9918551983710639640821979849707536480700625 : Rat) / 25864017407535567642202287962972878481248950126801)
def q11EdgeS005G038082P05LogP3 : Rat := ((31237222478731153701516379629403286530171382582154764773376265625 : Rat) / 131535801615747482470093313144162949744385729640951907912575447361142001049)
def q11EdgeS005G038082P05LogP4 : Rat := ((98377673453570264726851520675713048391038537179367892456187190174933475893090875390625 : Rat) / 668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601)
def q11EdgeS005G038082P05LogP5 : Rat := ((309828014982029468432614859441777354085123160148975116901985063811655630460457135043226213390204246103515625 : Rat) / 3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249)
def q11EdgeS005G038082P05LogP6 : Rat := ((975764068185746882164295298624796406610273365033104184324705938417372355636820908497994242043480753155738894357223232070556640625 : Rat) / 17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401)
theorem q11EdgeS005G038082P05LogH6_exact : hsum (q11EdgeS005G038082P05LogY ^ 2) 6 0 = q11EdgeS005G038082P05LogH6 := by
  have hBridge1 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge8 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P05LogH5_exact : hsum (q11EdgeS005G038082P05LogY ^ 2) 5 1 = q11EdgeS005G038082P05LogH5 := by
  have hBridge1 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge8 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3149373268399704894025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5085667842824142564747849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH6)) = q11EdgeS005G038082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 5 0 q11EdgeS005G038082P05LogH6 q11EdgeS005G038082P05LogH5 q11EdgeS005G038082P05LogH6_exact hBridge32
theorem q11EdgeS005G038082P05LogH4_exact : hsum (q11EdgeS005G038082P05LogY ^ 2) 4 2 = q11EdgeS005G038082P05LogH4 := by
  have hBridge1 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge8 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogH4 = N3.frac (6218965625609018395141396) (55942346271065568212226339) := by simp only [q11EdgeS005G038082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55942346271065568212226339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3149373268399704894025 : Int) * (1 : Int) * (55942346271065568212226339 : Int) = (3149373268399704894025 : Int) * 5085667842824142564747849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH5) = N3.frac (3149373268399704894025) (55942346271065568212226339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55942346271065568212226339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (55942346271065568212226339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55942346271065568212226339 + (3149373268399704894025 : Int) * 9) * (55942346271065568212226339 : Int) = (6218965625609018395141396 : Int) * 9 * 55942346271065568212226339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH5)) = N3.frac (6218965625609018395141396) (55942346271065568212226339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55942346271065568212226339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55942346271065568212226339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6218965625609018395141396 : Int) * 55942346271065568212226339 = (6218965625609018395141396 : Int) * 55942346271065568212226339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH5)) = q11EdgeS005G038082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 4 1 q11EdgeS005G038082P05LogH5 q11EdgeS005G038082P05LogH4 q11EdgeS005G038082P05LogH5_exact hBridge32
theorem q11EdgeS005G038082P05LogH3_exact : hsum (q11EdgeS005G038082P05LogY ^ 2) 3 3 = q11EdgeS005G038082P05LogH3 := by
  have hBridge1 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge8 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogH3 = N3.frac (284641292391579971892473121801865878060579945307111) (1991529340380238708449576173148911643056169159763677) := by simp only [q11EdgeS005G038082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P05LogH4 = N3.frac (6218965625609018395141396) (55942346271065568212226339) := by simp only [q11EdgeS005G038082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (55942346271065568212226339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (284504191482891244064225167592701663293738451394811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3149373268399704894025 : Int) * (6218965625609018395141396 : Int) * (284504191482891244064225167592701663293738451394811 : Int) = (19585844098389689749707744166316395263070558900 : Int) * 5085667842824142564747849 * 55942346271065568212226339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH4) = N3.frac (19585844098389689749707744166316395263070558900) (284504191482891244064225167592701663293738451394811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (284504191482891244064225167592701663293738451394811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1991529340380238708449576173148911643056169159763677 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 284504191482891244064225167592701663293738451394811 + (19585844098389689749707744166316395263070558900 : Int) * 7) * (1991529340380238708449576173148911643056169159763677 : Int) = (284641292391579971892473121801865878060579945307111 : Int) * 7 * 284504191482891244064225167592701663293738451394811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH4)) = N3.frac (284641292391579971892473121801865878060579945307111) (1991529340380238708449576173148911643056169159763677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1991529340380238708449576173148911643056169159763677 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1991529340380238708449576173148911643056169159763677 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (284641292391579971892473121801865878060579945307111 : Int) * 1991529340380238708449576173148911643056169159763677 = (284641292391579971892473121801865878060579945307111 : Int) * 1991529340380238708449576173148911643056169159763677 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH4)) = q11EdgeS005G038082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 3 2 q11EdgeS005G038082P05LogH4 q11EdgeS005G038082P05LogH3 q11EdgeS005G038082P05LogH4_exact hBridge32
theorem q11EdgeS005G038082P05LogH2_exact : hsum (q11EdgeS005G038082P05LogY ^ 2) 2 4 = q11EdgeS005G038082P05LogH2 := by
  have hBridge1 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge8 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogH2 = N3.frac (10132738932799260081544049420758941619501352751764119834834698282299603639648) (50641283622062780750985925560502735651588505911766484546341547234039670403865) := by simp only [q11EdgeS005G038082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P05LogH3 = N3.frac (284641292391579971892473121801865878060579945307111) (1991529340380238708449576173148911643056169159763677) := by simp only [q11EdgeS005G038082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1991529340380238708449576173148911643056169159763677 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10128256724412556150197185112100547130317701182353296909268309446807934080773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3149373268399704894025 : Int) * (284641292391579971892473121801865878060579945307111 : Int) * (10128256724412556150197185112100547130317701182353296909268309446807934080773 : Int) = (896441677340786269372861731678897836730313882164585113277767098333911775 : Int) * 5085667842824142564747849 * 1991529340380238708449576173148911643056169159763677 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH3) = N3.frac (896441677340786269372861731678897836730313882164585113277767098333911775) (10128256724412556150197185112100547130317701182353296909268309446807934080773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10128256724412556150197185112100547130317701182353296909268309446807934080773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50641283622062780750985925560502735651588505911766484546341547234039670403865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10128256724412556150197185112100547130317701182353296909268309446807934080773 + (896441677340786269372861731678897836730313882164585113277767098333911775 : Int) * 5) * (50641283622062780750985925560502735651588505911766484546341547234039670403865 : Int) = (10132738932799260081544049420758941619501352751764119834834698282299603639648 : Int) * 5 * 10128256724412556150197185112100547130317701182353296909268309446807934080773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH3)) = N3.frac (10132738932799260081544049420758941619501352751764119834834698282299603639648) (50641283622062780750985925560502735651588505911766484546341547234039670403865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50641283622062780750985925560502735651588505911766484546341547234039670403865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50641283622062780750985925560502735651588505911766484546341547234039670403865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10132738932799260081544049420758941619501352751764119834834698282299603639648 : Int) * 50641283622062780750985925560502735651588505911766484546341547234039670403865 = (10132738932799260081544049420758941619501352751764119834834698282299603639648 : Int) * 50641283622062780750985925560502735651588505911766484546341547234039670403865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH3)) = q11EdgeS005G038082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 2 3 q11EdgeS005G038082P05LogH3 q11EdgeS005G038082P05LogH2 q11EdgeS005G038082P05LogH3_exact hBridge32
theorem q11EdgeS005G038082P05LogH1_exact : hsum (q11EdgeS005G038082P05LogY ^ 2) 1 5 = q11EdgeS005G038082P05LogH1 := by
  have hBridge1 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge8 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogH1 = N3.frac (17176032197830233064476848491866073734261472525028832432456630759895670164163399453154853140406996399) (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277) := by simp only [q11EdgeS005G038082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P05LogH2 = N3.frac (10132738932799260081544049420758941619501352751764119834834698282299603639648) (50641283622062780750985925560502735651588505911766484546341547234039670403865) := by simp only [q11EdgeS005G038082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50641283622062780750985925560502735651588505911766484546341547234039670403865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3149373268399704894025 : Int) * (10132738932799260081544049420758941619501352751764119834834698282299603639648 : Int) * (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 : Int) = (6382355426126188690462369851540214428104800648267621784872998723899978570004465747149801625660640 : Int) * 5085667842824142564747849 * 50641283622062780750985925560502735651588505911766484546341547234039670403865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH2) = N3.frac (6382355426126188690462369851540214428104800648267621784872998723899978570004465747149801625660640) (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 + (6382355426126188690462369851540214428104800648267621784872998723899978570004465747149801625660640 : Int) * 3) * (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 : Int) = (17176032197830233064476848491866073734261472525028832432456630759895670164163399453154853140406996399 : Int) * 3 * 51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH2)) = N3.frac (17176032197830233064476848491866073734261472525028832432456630759895670164163399453154853140406996399) (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17176032197830233064476848491866073734261472525028832432456630759895670164163399453154853140406996399 : Int) * 51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 = (17176032197830233064476848491866073734261472525028832432456630759895670164163399453154853140406996399 : Int) * 51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH2)) = q11EdgeS005G038082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 1 4 q11EdgeS005G038082P05LogH2 q11EdgeS005G038082P05LogH1 q11EdgeS005G038082P05LogH2_exact hBridge32
theorem q11EdgeS005G038082P05LogH0_exact : hsum (q11EdgeS005G038082P05LogY ^ 2) 0 6 = q11EdgeS005G038082P05LogH0 := by
  have hBridge1 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge8 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P05LogH0 = N3.frac (262011501964856539859322880003758423126639332356483551788168942660364044174237552846399581141763184439415892578787318577713148) (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173) := by simp only [q11EdgeS005G038082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P05LogH1 = N3.frac (17176032197830233064476848491866073734261472525028832432456630759895670164163399453154853140406996399) (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277) := by simp only [q11EdgeS005G038082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3149373268399704894025 : Int) * (17176032197830233064476848491866073734261472525028832432456630759895670164163399453154853140406996399 : Int) * (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 : Int) = (54093736661019167744876828187146897773307327369088083679287427112046510652254035884794998676070648625583678873030851615975 : Int) * 5085667842824142564747849 * 51508949527212320627359158366043600559500103173141694432015273283515310556780184962223110016344007277 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH1) = N3.frac (54093736661019167744876828187146897773307327369088083679287427112046510652254035884794998676070648625583678873030851615975) (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 + (54093736661019167744876828187146897773307327369088083679287427112046510652254035884794998676070648625583678873030851615975 : Int) * 1) * (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 : Int) = (262011501964856539859322880003758423126639332356483551788168942660364044174237552846399581141763184439415892578787318577713148 : Int) * 1 * 261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH1)) = N3.frac (262011501964856539859322880003758423126639332356483551788168942660364044174237552846399581141763184439415892578787318577713148) (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (262011501964856539859322880003758423126639332356483551788168942660364044174237552846399581141763184439415892578787318577713148 : Int) * 261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 = (262011501964856539859322880003758423126639332356483551788168942660364044174237552846399581141763184439415892578787318577713148 : Int) * 261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P05LogY ^ 2) * q11EdgeS005G038082P05LogH1)) = q11EdgeS005G038082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 0 5 q11EdgeS005G038082P05LogH1 q11EdgeS005G038082P05LogH0 q11EdgeS005G038082P05LogH1_exact hBridge32
theorem q11EdgeS005G038082P05LogP0_exact : (q11EdgeS005G038082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P05LogP0 := by
  have hBridge1 : q11EdgeS005G038082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P05LogP1_exact : (q11EdgeS005G038082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P05LogP1 := by
  have hBridge1 : q11EdgeS005G038082P05LogP1 = N3.frac (3149373268399704894025) (5085667842824142564747849) := by simp only [q11EdgeS005G038082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge10 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3149373268399704894025 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 1 * 5085667842824142564747849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P05LogP0 * (q11EdgeS005G038082P05LogY ^ 2)) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3149373268399704894025 : Int) * 5085667842824142564747849 = (3149373268399704894025 : Int) * 5085667842824142564747849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P05LogP0 * (q11EdgeS005G038082P05LogY ^ 2)) = q11EdgeS005G038082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 0 q11EdgeS005G038082P05LogP0 q11EdgeS005G038082P05LogP1 q11EdgeS005G038082P05LogP0_exact hBridge19
theorem q11EdgeS005G038082P05LogP2_exact : (q11EdgeS005G038082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P05LogP2 := by
  have hBridge1 : q11EdgeS005G038082P05LogP2 = N3.frac (9918551983710639640821979849707536480700625) (25864017407535567642202287962972878481248950126801) := by simp only [q11EdgeS005G038082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P05LogP1 = N3.frac (3149373268399704894025) (5085667842824142564747849) := by simp only [q11EdgeS005G038082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge10 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge9.trans hBridge8
  have hInt11 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25864017407535567642202287962972878481248950126801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3149373268399704894025 : Int) * (3149373268399704894025 : Int) * (25864017407535567642202287962972878481248950126801 : Int) = (9918551983710639640821979849707536480700625 : Int) * 5085667842824142564747849 * 5085667842824142564747849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P05LogP1 * (q11EdgeS005G038082P05LogY ^ 2)) = N3.frac (9918551983710639640821979849707536480700625) (25864017407535567642202287962972878481248950126801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25864017407535567642202287962972878481248950126801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25864017407535567642202287962972878481248950126801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9918551983710639640821979849707536480700625 : Int) * 25864017407535567642202287962972878481248950126801 = (9918551983710639640821979849707536480700625 : Int) * 25864017407535567642202287962972878481248950126801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P05LogP1 * (q11EdgeS005G038082P05LogY ^ 2)) = q11EdgeS005G038082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 1 q11EdgeS005G038082P05LogP1 q11EdgeS005G038082P05LogP2 q11EdgeS005G038082P05LogP1_exact hBridge19
theorem q11EdgeS005G038082P05LogP3_exact : (q11EdgeS005G038082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P05LogP3 := by
  have hBridge1 : q11EdgeS005G038082P05LogP3 = N3.frac (31237222478731153701516379629403286530171382582154764773376265625) (131535801615747482470093313144162949744385729640951907912575447361142001049) := by simp only [q11EdgeS005G038082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P05LogP2 = N3.frac (9918551983710639640821979849707536480700625) (25864017407535567642202287962972878481248950126801) := by simp only [q11EdgeS005G038082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge10 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge9.trans hBridge8
  have hInt11 : (25864017407535567642202287962972878481248950126801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (131535801615747482470093313144162949744385729640951907912575447361142001049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9918551983710639640821979849707536480700625 : Int) * (3149373268399704894025 : Int) * (131535801615747482470093313144162949744385729640951907912575447361142001049 : Int) = (31237222478731153701516379629403286530171382582154764773376265625 : Int) * 25864017407535567642202287962972878481248950126801 * 5085667842824142564747849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P05LogP2 * (q11EdgeS005G038082P05LogY ^ 2)) = N3.frac (31237222478731153701516379629403286530171382582154764773376265625) (131535801615747482470093313144162949744385729640951907912575447361142001049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131535801615747482470093313144162949744385729640951907912575447361142001049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (131535801615747482470093313144162949744385729640951907912575447361142001049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31237222478731153701516379629403286530171382582154764773376265625 : Int) * 131535801615747482470093313144162949744385729640951907912575447361142001049 = (31237222478731153701516379629403286530171382582154764773376265625 : Int) * 131535801615747482470093313144162949744385729640951907912575447361142001049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P05LogP2 * (q11EdgeS005G038082P05LogY ^ 2)) = q11EdgeS005G038082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 2 q11EdgeS005G038082P05LogP2 q11EdgeS005G038082P05LogP3 q11EdgeS005G038082P05LogP2_exact hBridge19
theorem q11EdgeS005G038082P05LogP4_exact : (q11EdgeS005G038082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P05LogP4 := by
  have hBridge1 : q11EdgeS005G038082P05LogP4 = N3.frac (98377673453570264726851520675713048391038537179367892456187190174933475893090875390625) (668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601) := by simp only [q11EdgeS005G038082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P05LogP3 = N3.frac (31237222478731153701516379629403286530171382582154764773376265625) (131535801615747482470093313144162949744385729640951907912575447361142001049) := by simp only [q11EdgeS005G038082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge10 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge9.trans hBridge8
  have hInt11 : (131535801615747482470093313144162949744385729640951907912575447361142001049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31237222478731153701516379629403286530171382582154764773376265625 : Int) * (3149373268399704894025 : Int) * (668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601 : Int) = (98377673453570264726851520675713048391038537179367892456187190174933475893090875390625 : Int) * 131535801615747482470093313144162949744385729640951907912575447361142001049 * 5085667842824142564747849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P05LogP3 * (q11EdgeS005G038082P05LogY ^ 2)) = N3.frac (98377673453570264726851520675713048391038537179367892456187190174933475893090875390625) (668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (98377673453570264726851520675713048391038537179367892456187190174933475893090875390625 : Int) * 668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601 = (98377673453570264726851520675713048391038537179367892456187190174933475893090875390625 : Int) * 668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P05LogP3 * (q11EdgeS005G038082P05LogY ^ 2)) = q11EdgeS005G038082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 3 q11EdgeS005G038082P05LogP3 q11EdgeS005G038082P05LogP4 q11EdgeS005G038082P05LogP3_exact hBridge19
theorem q11EdgeS005G038082P05LogP5_exact : (q11EdgeS005G038082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P05LogP5 := by
  have hBridge1 : q11EdgeS005G038082P05LogP5 = N3.frac (309828014982029468432614859441777354085123160148975116901985063811655630460457135043226213390204246103515625) (3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249) := by simp only [q11EdgeS005G038082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P05LogP4 = N3.frac (98377673453570264726851520675713048391038537179367892456187190174933475893090875390625) (668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601) := by simp only [q11EdgeS005G038082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge10 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge9.trans hBridge8
  have hInt11 : (668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (98377673453570264726851520675713048391038537179367892456187190174933475893090875390625 : Int) * (3149373268399704894025 : Int) * (3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249 : Int) = (309828014982029468432614859441777354085123160148975116901985063811655630460457135043226213390204246103515625 : Int) * 668947396457302865290378680078488318954546794456385641974224328357341695542599804704196233978493601 * 5085667842824142564747849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P05LogP4 * (q11EdgeS005G038082P05LogY ^ 2)) = N3.frac (309828014982029468432614859441777354085123160148975116901985063811655630460457135043226213390204246103515625) (3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (309828014982029468432614859441777354085123160148975116901985063811655630460457135043226213390204246103515625 : Int) * 3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249 = (309828014982029468432614859441777354085123160148975116901985063811655630460457135043226213390204246103515625 : Int) * 3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P05LogP4 * (q11EdgeS005G038082P05LogY ^ 2)) = q11EdgeS005G038082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 4 q11EdgeS005G038082P05LogP4 q11EdgeS005G038082P05LogP5 q11EdgeS005G038082P05LogP4_exact hBridge19
theorem q11EdgeS005G038082P05LogP6_exact : (q11EdgeS005G038082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P05LogP6 := by
  have hBridge1 : q11EdgeS005G038082P05LogP6 = N3.frac (975764068185746882164295298624796406610273365033104184324705938417372355636820908497994242043480753155738894357223232070556640625) (17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401) := by simp only [q11EdgeS005G038082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P05LogP5 = N3.frac (309828014982029468432614859441777354085123160148975116901985063811655630460457135043226213390204246103515625) (3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249) := by simp only [q11EdgeS005G038082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge10 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge9.trans hBridge8
  have hInt11 : (3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (309828014982029468432614859441777354085123160148975116901985063811655630460457135043226213390204246103515625 : Int) * (3149373268399704894025 : Int) * (17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401 : Int) = (975764068185746882164295298624796406610273365033104184324705938417372355636820908497994242043480753155738894357223232070556640625 : Int) * 3402044262703837931059454586695730860115143182196291736421943574457818151475133750785906313546585893386887128570315425014249 * 5085667842824142564747849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P05LogP5 * (q11EdgeS005G038082P05LogY ^ 2)) = N3.frac (975764068185746882164295298624796406610273365033104184324705938417372355636820908497994242043480753155738894357223232070556640625) (17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (975764068185746882164295298624796406610273365033104184324705938417372355636820908497994242043480753155738894357223232070556640625 : Int) * 17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401 = (975764068185746882164295298624796406610273365033104184324705938417372355636820908497994242043480753155738894357223232070556640625 : Int) * 17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P05LogP5 * (q11EdgeS005G038082P05LogY ^ 2)) = q11EdgeS005G038082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05LogY ^ 2) 5 q11EdgeS005G038082P05LogP5 q11EdgeS005G038082P05LogP6 q11EdgeS005G038082P05LogP5_exact hBridge19
def q11EdgeS005G038082P05LogPositive : QI := ⟨((27367023859 : Rat) / 549755813888), ((6841755965 : Rat) / 137438953472)⟩
theorem q11EdgeS005G038082P05LogPositive_exact : logPos q11EdgeS005G038082P05LogArgument q11EdgeS005G038082P05LogK = q11EdgeS005G038082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P05LogArgument q11EdgeS005G038082P05LogK q11EdgeS005G038082P05LogDown q11EdgeS005G038082P05LogUp q11EdgeS005G038082P05LogY q11EdgeS005G038082P05LogH0 q11EdgeS005G038082P05LogP6 q11EdgeS005G038082P05LogPositive
    q11EdgeS005G038082P05LogDown_exact q11EdgeS005G038082P05LogUp_exact q11EdgeS005G038082P05LogY_exact q11EdgeS005G038082P05LogH0_exact q11EdgeS005G038082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P05LogDown = N3.frac (1155630904931) (1099511627776) := by simp only [q11EdgeS005G038082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P05LogUp = N3.frac (288907726233) (274877906944) := by simp only [q11EdgeS005G038082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P05LogY = N3.frac (56119277155) (2255142532707) := by simp only [q11EdgeS005G038082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P05LogH0 = N3.frac (262011501964856539859322880003758423126639332356483551788168942660364044174237552846399581141763184439415892578787318577713148) (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173) := by simp only [q11EdgeS005G038082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P05LogP6 = N3.frac (975764068185746882164295298624796406610273365033104184324705938417372355636820908497994242043480753155738894357223232070556640625) (17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401) := by simp only [q11EdgeS005G038082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1155630904931 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2255142532707 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2255142532707 ≤ (56119277155 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G038082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56119277155 : Int) * (262011501964856539859322880003758423126639332356483551788168942660364044174237552846399581141763184439415892578787318577713148 : Int) * (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 : Int) = (14703896096563611230179645413563726389109634356237659703999048743120272828210700338996057237970519492930963781940673205061964558699533940 : Int) * 2255142532707 * 261957408228195520691578003175571276228866025029114463704489655233251997663585298810514786143087113790790308899914287726097173 := by decide +kernel
  have hBridge21 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0) = N3.frac (14703896096563611230179645413563726389109634356237659703999048743120272828210700338996057237970519492930963781940673205061964558699533940) (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (14703896096563611230179645413563726389109634356237659703999048743120272828210700338996057237970519492930963781940673205061964558699533940 : Int) * (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 : Int) = (29407792193127222460359290827127452778219268712475319407998097486240545656421400677992114475941038985861927563881346410123929117399067880 : Int) * 1 * 590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) = N3.frac (29407792193127222460359290827127452778219268712475319407998097486240545656421400677992114475941038985861927563881346410123929117399067880) (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39017725379050692356009307670429494320985799965791285109453578362226039981791688039295350040726509790809933628495891251848546085141390464139600903687282745315507 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56119277155 : Int) * (975764068185746882164295298624796406610273365033104184324705938417372355636820908497994242043480753155738894357223232070556640625 : Int) * (39017725379050692356009307670429494320985799965791285109453578362226039981791688039295350040726509790809933628495891251848546085141390464139600903687282745315507 : Int) = (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875 : Int) * 2255142532707 * 17301667106697278020019327146580476106400446071036262880980039316367765700549377820437887924006801991590092816555373108693556091954832727675917100401 := by decide +kernel
  have hBridge31 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) = N3.frac (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875) (39017725379050692356009307670429494320985799965791285109453578362226039981791688039295350040726509790809933628495891251848546085141390464139600903687282745315507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2255142532707 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (56119277155 : Int) * (56119277155 : Int) * (5085667842824142564747849 : Int) = (3149373268399704894025 : Int) * 2255142532707 * 2255142532707 := by decide +kernel
  have hBridge36 : (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) = N3.frac (3149373268399704894025) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G038082P05LogY ^ 2) = (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogY) := pow_two q11EdgeS005G038082P05LogY
  have hBridge38 : (q11EdgeS005G038082P05LogY ^ 2) = N3.frac (3149373268399704894025) (5085667842824142564747849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5085667842824142564747849 - (3149373268399704894025 : Int) * 1) * (5085667842824142564747849 : Int) = (5082518469555742859853824 : Int) * 1 * 5085667842824142564747849 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2)) = N3.frac (5082518469555742859853824) (5085667842824142564747849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39017725379050692356009307670429494320985799965791285109453578362226039981791688039295350040726509790809933628495891251848546085141390464139600903687282745315507 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5085667842824142564747849 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (38993563089042718645748800868687635839105022730415667367840050168957692111655130005334046180568723976860907192985621559061338234133035732777999116656095298322432 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5082518469555742859853824 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875 : Int) * 5085667842824142564747849 * (38993563089042718645748800868687635839105022730415667367840050168957692111655130005334046180568723976860907192985621559061338234133035732777999116656095298322432 : Int) = (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875 : Int) * 39017725379050692356009307670429494320985799965791285109453578362226039981791688039295350040726509790809933628495891251848546085141390464139600903687282745315507 * (5082518469555742859853824 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))) = N3.frac (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875) (38993563089042718645748800868687635839105022730415667367840050168957692111655130005334046180568723976860907192985621559061338234133035732777999116656095298322432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38993563089042718645748800868687635839105022730415667367840050168957692111655130005334046180568723976860907192985621559061338234133035732777999116656095298322432 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875 : Int) * (19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216 : Int) = (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875 : Int) * 1 * 38993563089042718645748800868687635839105022730415667367840050168957692111655130005334046180568723976860907192985621559061338234133035732777999116656095298322432 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2)))) = N3.frac (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875) (19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G038082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G038082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G038082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((288907726233 : Int) * 1099511627776 - (1155630904931 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G038082P05LogUp - q11EdgeS005G038082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1155630904931 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1155630904931 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1155630904931 : Int) = (1 : Int) * 1099511627776 * (1155630904931 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G038082P05LogUp - q11EdgeS005G038082P05LogDown) / q11EdgeS005G038082P05LogDown) = N3.frac (1) (1155630904931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((29407792193127222460359290827127452778219268712475319407998097486240545656421400677992114475941038985861927563881346410123929117399067880 : Int) * 19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216 - (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875 : Int) * 590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311) * (500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 : Int) = (24910941161737715591401714117198124486561197947602096902933584646336350999796901434763340752893140018679984869993033972805223226301798474619346049537492351767395 : Int) * 590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 * 19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) = N3.frac (24910941161737715591401714117198124486561197947602096902933584646336350999796901434763340752893140018679984869993033972805223226301798474619346049537492351767395) (500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G038082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((24910941161737715591401714117198124486561197947602096902933584646336350999796901434763340752893140018679984869993033972805223226301798474619346049537492351767395 : Int) * 1 + (0 : Int) * 500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544) * (500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 : Int) = (24910941161737715591401714117198124486561197947602096902933584646336350999796901434763340752893140018679984869993033972805223226301798474619346049537492351767395 : Int) * 500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) + ((q11EdgeS005G038082P05LogK : Rat) * L2.lo)) = N3.frac (24910941161737715591401714117198124486561197947602096902933584646336350999796901434763340752893140018679984869993033972805223226301798474619346049537492351767395) (500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((29407792193127222460359290827127452778219268712475319407998097486240545656421400677992114475941038985861927563881346410123929117399067880 : Int) * 19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216 + (54759174180406247300855214108788439898010005042607259470108379071918881292817979087097833630832249947255051891246276136772452630360107421875 : Int) * 590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311) * (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Int) = (74732823485213146782638055175376935544015296815559710453094294715570570957787394681365529977773388835453020989127268410292947670157321948920995853687933598270935 : Int) * 590751293053094367940797842285807496666365231466740845091948826709597146855024997305675709305193941893897564943703589797846702619612737311 * 19496781544521359322874400434343817919552511365207833683920025084478846055827565002667023090284361988430453596492810779530669117066517866388999558328047649161216 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) = N3.frac (74732823485213146782638055175376935544015296815559710453094294715570570957787394681365529977773388835453020989127268410292947670157321948920995853687933598270935) (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1155630904931 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((74732823485213146782638055175376935544015296815559710453094294715570570957787394681365529977773388835453020989127268410292947670157321948920995853687933598270935 : Int) * 1155630904931 + (1 : Int) * 1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632) * (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Int) = (74732823486512222614309224353953584553558930266124148311572949200755759987482519691325077685518855862216495351173534954117456085798691978475005061975054996571607 : Int) * 1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 * 1155630904931 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) + ((q11EdgeS005G038082P05LogUp - q11EdgeS005G038082P05LogDown) / q11EdgeS005G038082P05LogDown)) = N3.frac (74732823486512222614309224353953584553558930266124148311572949200755759987482519691325077685518855862216495351173534954117456085798691978475005061975054996571607) (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G038082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((74732823486512222614309224353953584553558930266124148311572949200755759987482519691325077685518855862216495351173534954117456085798691978475005061975054996571607 : Int) * 1 + (0 : Int) * 1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632) * (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Int) = (74732823486512222614309224353953584553558930266124148311572949200755759987482519691325077685518855862216495351173534954117456085798691978475005061975054996571607 : Int) * 1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) + ((q11EdgeS005G038082P05LogUp - q11EdgeS005G038082P05LogDown) / q11EdgeS005G038082P05LogDown)) + ((q11EdgeS005G038082P05LogK : Rat) * L2.hi)) = N3.frac (74732823486512222614309224353953584553558930266124148311572949200755759987482519691325077685518855862216495351173534954117456085798691978475005061975054996571607) (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 : Nat) := by decide +kernel
  have hInt113 : (54734047718 : Int) * 500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 ≤ (24910941161737715591401714117198124486561197947602096902933584646336350999796901434763340752893140018679984869993033972805223226301798474619346049537492351767395 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (24910941161737715591401714117198124486561197947602096902933584646336350999796901434763340752893140018679984869993033972805223226301798474619346049537492351767395 : Int) * 1099511627776 < ((54734047718 : Int)+1) * 500417392976048222620442944481491326601847791707001064553947310501623715432907501735120259317298624369714975643315476674620507338040625237317655330419889661804544 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) + ((q11EdgeS005G038082P05LogK : Rat) * L2.lo))) = N3.frac (54734047718) 1099511627776 := root129_rdn_cert (54734047718 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 : Nat) := by decide +kernel
  have hInt117 : ((54734047720 : Int)-1) * 1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 < (74732823486512222614309224353953584553558930266124148311572949200755759987482519691325077685518855862216495351173534954117456085798691978475005061975054996571607 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (74732823486512222614309224353953584553558930266124148311572949200755759987482519691325077685518855862216495351173534954117456085798691978475005061975054996571607 : Int) * 1099511627776 ≤ (54734047720 : Int) * 1501252178928144667861328833444473979805543375121003193661841931504871146298722505205360777951895873109144926929946430023861522014121875711952965991259668985413632 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) + ((q11EdgeS005G038082P05LogUp - q11EdgeS005G038082P05LogDown) / q11EdgeS005G038082P05LogDown)) + ((q11EdgeS005G038082P05LogK : Rat) * L2.hi))) = N3.frac (54734047720) 1099511627776 := root129_rup_cert (54734047720 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G038082P05LogPositive.lo = N3.frac (27367023859) (549755813888) := by simp only [q11EdgeS005G038082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G038082P05LogPositive.hi = N3.frac (6841755965) (137438953472) := by simp only [q11EdgeS005G038082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (54734047718 : Int) * 549755813888 = (27367023859 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) + ((q11EdgeS005G038082P05LogK : Rat) * L2.lo))) = q11EdgeS005G038082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (54734047720 : Int) * 137438953472 = (6841755965 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G038082P05LogY * q11EdgeS005G038082P05LogP6) / ((1 : Rat) - (q11EdgeS005G038082P05LogY ^ 2))))) + ((q11EdgeS005G038082P05LogUp - q11EdgeS005G038082P05LogDown) / q11EdgeS005G038082P05LogDown)) + ((q11EdgeS005G038082P05LogK : Rat) * L2.hi))) = q11EdgeS005G038082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G038082P05LogValue : QI := ⟨((27367023859 : Rat) / 549755813888), ((6841755965 : Rat) / 137438953472)⟩
theorem q11EdgeS005G038082P05LogValue_exact : logI q11EdgeS005G038082P05LogArgument = q11EdgeS005G038082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P05LogArgument q11EdgeS005G038082P05LogK q11EdgeS005G038082P05LogPositive q11EdgeS005G038082P05LogValue q11EdgeS005G038082P05LogK_exact q11EdgeS005G038082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P05LogArgument = N3.frac (223690298436842270631429217363891912858291189049) (212827541304434848421565558321339993439506250000) := by simp only [q11EdgeS005G038082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (212827541304434848421565558321339993439506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 212827541304434848421565558321339993439506250000 < (223690298436842270631429217363891912858291189049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P05LogPositive.lo = N3.frac (27367023859) (549755813888) := by simp only [q11EdgeS005G038082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P05LogPositive.hi = N3.frac (6841755965) (137438953472) := by simp only [q11EdgeS005G038082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P05LogValue.lo = N3.frac (27367023859) (549755813888) := by simp only [q11EdgeS005G038082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P05LogValue.hi = N3.frac (6841755965) (137438953472) := by simp only [q11EdgeS005G038082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (27367023859 : Int) * 549755813888 = (27367023859 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P05LogPositive.lo = q11EdgeS005G038082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6841755965 : Int) * 137438953472 = (6841755965 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P05LogPositive.hi = q11EdgeS005G038082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P05AtanMagnitude : Rat := ((471360054828867900638507 : Rat) / 38858681765712500000000)
def q11EdgeS005G038082P05AtanReduced : Rat := ((38858681765712500000000 : Rat) / 471360054828867900638507)
def q11EdgeS005G038082P05AtanRatio : Rat := ((38858681765712500000000 : Rat) / 471360054828867900638507)
def q11EdgeS005G038082P05AtanDown : Rat := ((22660794017 : Rat) / 274877906944)
def q11EdgeS005G038082P05AtanUp : Rat := ((90643176069 : Rat) / 1099511627776)
def q11EdgeS005G038082P05AtanIndex : Nat := 0
theorem q11EdgeS005G038082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P05AtanArgument = q11EdgeS005G038082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P05AtanArgument = N3.frac (-471360054828867900638507) (38858681765712500000000) := by simp only [q11EdgeS005G038082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (38858681765712500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-471360054828867900638507 : Int) * 1 < (0 : Int) * 38858681765712500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P05AtanArgument) = N3.frac (471360054828867900638507) (38858681765712500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-471360054828867900638507) (38858681765712500000000))
  have hBridge8 : q11EdgeS005G038082P05AtanMagnitude = N3.frac (471360054828867900638507) (38858681765712500000000) := by simp only [q11EdgeS005G038082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (471360054828867900638507 : Int) * 38858681765712500000000 = (471360054828867900638507 : Int) * 38858681765712500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P05AtanArgument) = q11EdgeS005G038082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P05AtanMagnitude = q11EdgeS005G038082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P05AtanMagnitude = N3.frac (471360054828867900638507) (38858681765712500000000) := by simp only [q11EdgeS005G038082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (38858681765712500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 38858681765712500000000 < (471360054828867900638507 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (38858681765712500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 38858681765712500000000 * (471360054828867900638507 : Int) = (38858681765712500000000 : Int) * 1 * (471360054828867900638507 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P05AtanMagnitude) = N3.frac (38858681765712500000000) (471360054828867900638507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P05AtanReduced = N3.frac (38858681765712500000000) (471360054828867900638507) := by simp only [q11EdgeS005G038082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (38858681765712500000000 : Int) * 471360054828867900638507 = (38858681765712500000000 : Int) * 471360054828867900638507 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P05AtanMagnitude) = q11EdgeS005G038082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P05AtanIndex_exact : atIdx q11EdgeS005G038082P05AtanReduced = q11EdgeS005G038082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P05AtanReduced = N3.frac (38858681765712500000000) (471360054828867900638507) := by simp only [q11EdgeS005G038082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (471360054828867900638507 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (38858681765712500000000 : Int) * 8 < (1 : Int) * 471360054828867900638507 := by decide +kernel
  have hBridge13 : q11EdgeS005G038082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G038082P05AtanIndex]
theorem q11EdgeS005G038082P05AtanRatio_exact : (q11EdgeS005G038082P05AtanReduced - (q11EdgeS005G038082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P05AtanReduced * ((q11EdgeS005G038082P05AtanIndex : Rat) / 4)) = q11EdgeS005G038082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P05AtanReduced = N3.frac (38858681765712500000000) (471360054828867900638507) := by simp only [q11EdgeS005G038082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G038082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G038082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G038082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((38858681765712500000000 : Int) * 1 - (0 : Int) * 471360054828867900638507) * (471360054828867900638507 : Int) = (38858681765712500000000 : Int) * 471360054828867900638507 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P05AtanReduced - ((q11EdgeS005G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (38858681765712500000000) (471360054828867900638507) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38858681765712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 471360054828867900638507 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P05AtanReduced * ((q11EdgeS005G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P05AtanReduced * ((q11EdgeS005G038082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (38858681765712500000000 : Int) * 1 * (471360054828867900638507 : Int) = (38858681765712500000000 : Int) * 471360054828867900638507 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P05AtanReduced - ((q11EdgeS005G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P05AtanReduced * ((q11EdgeS005G038082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38858681765712500000000) (471360054828867900638507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P05AtanRatio = N3.frac (38858681765712500000000) (471360054828867900638507) := by simp only [q11EdgeS005G038082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (471360054828867900638507 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (38858681765712500000000 : Int) * 471360054828867900638507 = (38858681765712500000000 : Int) * 471360054828867900638507 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P05AtanReduced - ((q11EdgeS005G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P05AtanReduced * ((q11EdgeS005G038082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P05AtanDown_exact : rdn q11EdgeS005G038082P05AtanRatio = q11EdgeS005G038082P05AtanDown := by
  have hBridge1 : q11EdgeS005G038082P05AtanRatio = N3.frac (38858681765712500000000) (471360054828867900638507) := by simp only [q11EdgeS005G038082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (471360054828867900638507 : Nat) := by decide +kernel
  have hInt3 : (90643176068 : Int) * 471360054828867900638507 ≤ (38858681765712500000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38858681765712500000000 : Int) * 1099511627776 < ((90643176068 : Int)+1) * 471360054828867900638507 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P05AtanRatio) = N3.frac (90643176068) 1099511627776 := root129_rdn_cert (90643176068 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (90643176068 : Int) * 274877906944 = (22660794017 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P05AtanRatio) = q11EdgeS005G038082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P05AtanUp_exact : rup q11EdgeS005G038082P05AtanRatio = q11EdgeS005G038082P05AtanUp := by
  have hBridge1 : q11EdgeS005G038082P05AtanRatio = N3.frac (38858681765712500000000) (471360054828867900638507) := by simp only [q11EdgeS005G038082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (471360054828867900638507 : Nat) := by decide +kernel
  have hInt3 : ((90643176069 : Int)-1) * 471360054828867900638507 < (38858681765712500000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (38858681765712500000000 : Int) * 1099511627776 ≤ (90643176069 : Int) * 471360054828867900638507 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P05AtanRatio) = N3.frac (90643176069) 1099511627776 := root129_rup_cert (90643176069 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P05AtanUp = N3.frac (90643176069) (1099511627776) := by simp only [q11EdgeS005G038082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (90643176069 : Int) * 1099511627776 = (90643176069 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P05AtanRatio) = q11EdgeS005G038082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P05AtanH0 : Rat := ((8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G038082P05AtanH1 : Rat := ((37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G038082P05AtanH2 : Rat := ((297488358508731302262521960590261647105631090452291317666939251945202053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G038082P05AtanH3 : Rat := ((562219111486307559866396971717124965167109123519 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G038082P05AtanH4 : Rat := ((826514896715729430643895 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G038082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P05AtanP1 : Rat := ((513511585480902996289 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G038082P05AtanP2 : Rat := ((263694148423110744942494707969737947771521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G038082P05AtanP3 : Rat := ((135410000238788155346501433120568823659973993592255239282885569 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G038082P05AtanP4 : Rat := ((69534603912589558973535604510970526940332837202460400487041663026815190810018653441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G038082P05AtanP5 : Rat := ((35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G038082P05AtanP6 : Rat := ((18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G038082P05AtanH6_exact : hsum (-q11EdgeS005G038082P05AtanDown ^ 2) 6 0 = q11EdgeS005G038082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge8 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (-513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P05AtanH5_exact : hsum (-q11EdgeS005G038082P05AtanDown ^ 2) 5 1 = q11EdgeS005G038082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge8 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (-513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-513511585480902996289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH6)) = q11EdgeS005G038082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P05AtanDown ^ 2) 5 0 q11EdgeS005G038082P05AtanH6 q11EdgeS005G038082P05AtanH5 q11EdgeS005G038082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b248a0ea1ac0c6ea : q11EdgeS005G038082P05AtanH4 = N3.frac (826514896715729430643895) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanH4_exact : hsum (-q11EdgeS005G038082P05AtanDown ^ 2) 4 2 = q11EdgeS005G038082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge8 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (-513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P05AtanH4 = N3.frac (826514896715729430643895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b248a0ea1ac0c6ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-513511585480902996289 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-513511585480902996289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH5) = N3.frac (-513511585480902996289) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-513511585480902996289 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826514896715729430643895 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH5)) = N3.frac (826514896715729430643895) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826514896715729430643895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826514896715729430643895 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH5)) = q11EdgeS005G038082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P05AtanDown ^ 2) 4 1 q11EdgeS005G038082P05AtanH5 q11EdgeS005G038082P05AtanH4 q11EdgeS005G038082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e1048ee3c1fa0a8f : q11EdgeS005G038082P05AtanH3 = N3.frac (562219111486307559866396971717124965167109123519) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanH3_exact : hsum (-q11EdgeS005G038082P05AtanDown ^ 2) 3 3 = q11EdgeS005G038082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge8 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (-513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P05AtanH3 = N3.frac (562219111486307559866396971717124965167109123519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e1048ee3c1fa0a8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P05AtanH4 = N3.frac (826514896715729430643895) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b248a0ea1ac0c6ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-513511585480902996289 : Int) * (826514896715729430643895 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-424424975036079004669181740696444120065505655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH4) = N3.frac (-424424975036079004669181740696444120065505655) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-424424975036079004669181740696444120065505655 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562219111486307559866396971717124965167109123519 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH4)) = N3.frac (562219111486307559866396971717124965167109123519) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562219111486307559866396971717124965167109123519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562219111486307559866396971717124965167109123519 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH4)) = q11EdgeS005G038082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P05AtanDown ^ 2) 3 2 q11EdgeS005G038082P05AtanH4 q11EdgeS005G038082P05AtanH3 q11EdgeS005G038082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_816d361268728463 : q11EdgeS005G038082P05AtanH2 = N3.frac (297488358508731302262521960590261647105631090452291317666939251945202053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanH2_exact : hsum (-q11EdgeS005G038082P05AtanDown ^ 2) 2 4 = q11EdgeS005G038082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge8 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (-513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P05AtanH2 = N3.frac (297488358508731302262521960590261647105631090452291317666939251945202053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_816d361268728463
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P05AtanH3 = N3.frac (562219111486307559866396971717124965167109123519) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e1048ee3c1fa0a8f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-513511585480902996289 : Int) * (562219111486307559866396971717124965167109123519 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-288706027326998356149180538922403560731513380967710000707515699620991 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH3) = N3.frac (-288706027326998356149180538922403560731513380967710000707515699620991) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-288706027326998356149180538922403560731513380967710000707515699620991 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297488358508731302262521960590261647105631090452291317666939251945202053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH3)) = N3.frac (297488358508731302262521960590261647105631090452291317666939251945202053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297488358508731302262521960590261647105631090452291317666939251945202053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297488358508731302262521960590261647105631090452291317666939251945202053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH3)) = q11EdgeS005G038082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P05AtanDown ^ 2) 2 3 q11EdgeS005G038082P05AtanH3 q11EdgeS005G038082P05AtanH2 q11EdgeS005G038082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2205d0ff221faad1 : q11EdgeS005G038082P05AtanH1 = N3.frac (37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanH1_exact : hsum (-q11EdgeS005G038082P05AtanDown ^ 2) 1 5 = q11EdgeS005G038082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge8 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (-513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P05AtanH1 = N3.frac (37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2205d0ff221faad1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P05AtanH2 = N3.frac (297488358508731302262521960590261647105631090452291317666939251945202053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_816d361268728463
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-513511585480902996289 : Int) * (297488358508731302262521960590261647105631090452291317666939251945202053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-152763718639929890331886849106064529687442884811012817299669752236626046597475943925214181317 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH2) = N3.frac (-152763718639929890331886849106064529687442884811012817299669752236626046597475943925214181317) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-152763718639929890331886849106064529687442884811012817299669752236626046597475943925214181317 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH2)) = N3.frac (37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH2)) = q11EdgeS005G038082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P05AtanDown ^ 2) 1 4 q11EdgeS005G038082P05AtanH2 q11EdgeS005G038082P05AtanH1 q11EdgeS005G038082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7cd1aa03d1a56920 : q11EdgeS005G038082P05AtanH0 = N3.frac (8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanH0_exact : hsum (-q11EdgeS005G038082P05AtanDown ^ 2) 0 6 = q11EdgeS005G038082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge8 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (-513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P05AtanH0 = N3.frac (8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7cd1aa03d1a56920
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P05AtanH1 = N3.frac (37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2205d0ff221faad1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-513511585480902996289 : Int) * (37491661124021372983908989472699243886543693030135489094456205751832340373028986386343969327163 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-19252402346108948985236980580711572577583836529241955315952023205868014444360054487555857560224261084973198015898107 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH1) = N3.frac (-19252402346108948985236980580711572577583836529241955315952023205868014444360054487555857560224261084973198015898107) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-19252402346108948985236980580711572577583836529241955315952023205868014444360054487555857560224261084973198015898107 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH1)) = N3.frac (8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P05AtanDown ^ 2)) * q11EdgeS005G038082P05AtanH1)) = q11EdgeS005G038082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P05AtanDown ^ 2) 0 5 q11EdgeS005G038082P05AtanH1 q11EdgeS005G038082P05AtanH0 q11EdgeS005G038082P05AtanH1_exact hBridge33
theorem q11EdgeS005G038082P05AtanP0_exact : (q11EdgeS005G038082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a78e4016ea65314b : q11EdgeS005G038082P05AtanP1 = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanP1_exact : (q11EdgeS005G038082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P05AtanP1 = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a78e4016ea65314b
  have hBridge2 : q11EdgeS005G038082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge10 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (513511585480902996289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P05AtanP0 * (q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (513511585480902996289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (513511585480902996289 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P05AtanP0 * (q11EdgeS005G038082P05AtanDown ^ 2)) = q11EdgeS005G038082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05AtanDown ^ 2) 0 q11EdgeS005G038082P05AtanP0 q11EdgeS005G038082P05AtanP1 q11EdgeS005G038082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f450bf37b416974 : q11EdgeS005G038082P05AtanP2 = N3.frac (263694148423110744942494707969737947771521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanP2_exact : (q11EdgeS005G038082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P05AtanP2 = N3.frac (263694148423110744942494707969737947771521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0f450bf37b416974
  have hBridge2 : q11EdgeS005G038082P05AtanP1 = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a78e4016ea65314b
  have hBridge3 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge10 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (513511585480902996289 : Int) * (513511585480902996289 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (263694148423110744942494707969737947771521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P05AtanP1 * (q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (263694148423110744942494707969737947771521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (263694148423110744942494707969737947771521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (263694148423110744942494707969737947771521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P05AtanP1 * (q11EdgeS005G038082P05AtanDown ^ 2)) = q11EdgeS005G038082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05AtanDown ^ 2) 1 q11EdgeS005G038082P05AtanP1 q11EdgeS005G038082P05AtanP2 q11EdgeS005G038082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e3b11e583fbadb61 : q11EdgeS005G038082P05AtanP3 = N3.frac (135410000238788155346501433120568823659973993592255239282885569) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanP3_exact : (q11EdgeS005G038082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P05AtanP3 = N3.frac (135410000238788155346501433120568823659973993592255239282885569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e3b11e583fbadb61
  have hBridge2 : q11EdgeS005G038082P05AtanP2 = N3.frac (263694148423110744942494707969737947771521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0f450bf37b416974
  have hBridge3 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge10 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (263694148423110744942494707969737947771521 : Int) * (513511585480902996289 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (135410000238788155346501433120568823659973993592255239282885569 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P05AtanP2 * (q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (135410000238788155346501433120568823659973993592255239282885569) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135410000238788155346501433120568823659973993592255239282885569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (135410000238788155346501433120568823659973993592255239282885569 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P05AtanP2 * (q11EdgeS005G038082P05AtanDown ^ 2)) = q11EdgeS005G038082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05AtanDown ^ 2) 2 q11EdgeS005G038082P05AtanP2 q11EdgeS005G038082P05AtanP3 q11EdgeS005G038082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33a5880d4a8325a5 : q11EdgeS005G038082P05AtanP4 = N3.frac (69534603912589558973535604510970526940332837202460400487041663026815190810018653441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanP4_exact : (q11EdgeS005G038082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P05AtanP4 = N3.frac (69534603912589558973535604510970526940332837202460400487041663026815190810018653441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33a5880d4a8325a5
  have hBridge2 : q11EdgeS005G038082P05AtanP3 = N3.frac (135410000238788155346501433120568823659973993592255239282885569) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e3b11e583fbadb61
  have hBridge3 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge10 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135410000238788155346501433120568823659973993592255239282885569 : Int) * (513511585480902996289 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (69534603912589558973535604510970526940332837202460400487041663026815190810018653441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P05AtanP3 * (q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (69534603912589558973535604510970526940332837202460400487041663026815190810018653441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69534603912589558973535604510970526940332837202460400487041663026815190810018653441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (69534603912589558973535604510970526940332837202460400487041663026815190810018653441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P05AtanP3 * (q11EdgeS005G038082P05AtanDown ^ 2)) = q11EdgeS005G038082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05AtanDown ^ 2) 3 q11EdgeS005G038082P05AtanP3 q11EdgeS005G038082P05AtanP4 q11EdgeS005G038082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4ba17fa9ea4f4edf : q11EdgeS005G038082P05AtanP5 = N3.frac (35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanP5_exact : (q11EdgeS005G038082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P05AtanP5 = N3.frac (35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4ba17fa9ea4f4edf
  have hBridge2 : q11EdgeS005G038082P05AtanP4 = N3.frac (69534603912589558973535604510970526940332837202460400487041663026815190810018653441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33a5880d4a8325a5
  have hBridge3 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge10 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69534603912589558973535604510970526940332837202460400487041663026815190810018653441 : Int) * (513511585480902996289 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P05AtanP4 * (q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P05AtanP4 * (q11EdgeS005G038082P05AtanDown ^ 2)) = q11EdgeS005G038082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05AtanDown ^ 2) 4 q11EdgeS005G038082P05AtanP4 q11EdgeS005G038082P05AtanP5 q11EdgeS005G038082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a11cd1da3da5208e : q11EdgeS005G038082P05AtanP6 = N3.frac (18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanP6_exact : (q11EdgeS005G038082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P05AtanP6 = N3.frac (18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a11cd1da3da5208e
  have hBridge2 : q11EdgeS005G038082P05AtanP5 = N3.frac (35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4ba17fa9ea4f4edf
  have hBridge3 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22660794017 : Int) * (22660794017 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (513511585480902996289 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P05AtanDown ^ 2) = (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanDown) := pow_two q11EdgeS005G038082P05AtanDown
  have hBridge10 : (q11EdgeS005G038082P05AtanDown ^ 2) = N3.frac (513511585480902996289) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35706824700940465250284382885791964642764146636357663087435191459025016802103006821652841384758000080449 : Int) * (513511585480902996289 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P05AtanP5 * (q11EdgeS005G038082P05AtanDown ^ 2)) = N3.frac (18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P05AtanP5 * (q11EdgeS005G038082P05AtanDown ^ 2)) = q11EdgeS005G038082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P05AtanDown ^ 2) 5 q11EdgeS005G038082P05AtanP5 q11EdgeS005G038082P05AtanP6 q11EdgeS005G038082P05AtanP5_exact hBridge19
def q11EdgeS005G038082P05AtanSeries : QI := ⟨((189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Rat) / (45045 * 2 ^ 494)), ((189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G038082P05AtanShifted : QI := ⟨((189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Rat) / (45045 * 2 ^ 494)), ((189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G038082P05AtanPositive : QI := ⟨((65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563 : Rat) / (859165191650390625 * 2 ^ 494)), ((65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS005G038082P05AtanValue : QI := ⟨((-818335080975 : Rat) / 549755813888), ((-409167540487 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f68e0b9f589a960a : q11EdgeS005G038082P05AtanSeries.lo = N3.frac (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f861fdd7429a271 : q11EdgeS005G038082P05AtanSeries.hi = N3.frac (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanSeries_exact : atser q11EdgeS005G038082P05AtanRatio = q11EdgeS005G038082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P05AtanRatio q11EdgeS005G038082P05AtanDown q11EdgeS005G038082P05AtanUp q11EdgeS005G038082P05AtanH0 q11EdgeS005G038082P05AtanP6 q11EdgeS005G038082P05AtanSeries
    q11EdgeS005G038082P05AtanDown_exact q11EdgeS005G038082P05AtanUp_exact q11EdgeS005G038082P05AtanH0_exact q11EdgeS005G038082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P05AtanDown = N3.frac (22660794017) (274877906944) := by simp only [q11EdgeS005G038082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P05AtanUp = N3.frac (90643176069) (1099511627776) := by simp only [q11EdgeS005G038082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P05AtanH0 = N3.frac (8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7cd1aa03d1a56920
  have hBridge7 : q11EdgeS005G038082P05AtanP6 = N3.frac (18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a11cd1da3da5208e
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (22660794017 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G038082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22660794017 : Int) * (8513744564560570455423942641106639792084997199230931338711600267151096106695504618546846178263290282377212176134921733 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (192928211890860445210377844600140521259453828487794045881613631822353160289597484700762239110608083881627770218097784591929671461 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanH0) = N3.frac (192928211890860445210377844600140521259453828487794045881613631822353160289597484700762239110608083881627770218097784591929671461) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22660794017 : Int) * (18335868164668608287959301251497349783090444003833667819491399835115957093447058516992667836189733528042075635516227148453761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (415505331602423169479504746939431756256012181251947504787096149366550467004413813548116340135196649609080169285567592872093958069947937 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanP6) = N3.frac (415505331602423169479504746939431756256012181251947504787096149366550467004413813548116340135196649609080169285567592872093958069947937) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (415505331602423169479504746939431756256012181251947504787096149366550467004413813548116340135196649609080169285567592872093958069947937 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (415505331602423169479504746939431756256012181251947504787096149366550467004413813548116340135196649609080169285567592872093958069947937 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanP6) / (13 : Rat)) = N3.frac (415505331602423169479504746939431756256012181251947504787096149366550467004413813548116340135196649609080169285567592872093958069947937) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((192928211890860445210377844600140521259453828487794045881613631822353160289597484700762239110608083881627770218097784591929671461 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (415505331602423169479504746939431756256012181251947504787096149366550467004413813548116340135196649609080169285567592872093958069947937 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanH0) - ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanP6) / (13 : Rat))) = N3.frac (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((192928211890860445210377844600140521259453828487794045881613631822353160289597484700762239110608083881627770218097784591929671461 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (415505331602423169479504746939431756256012181251947504787096149366550467004413813548116340135196649609080169285567592872093958069947937 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189504166058142879095025258972157660813356168991440943140419228832612550569177270539867361774233647616423904439736800759032889499997716708879231215811753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanH0) + ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanP6) / (13 : Rat))) = N3.frac (189504166058142879095025258972157660813356168991440943140419228832612550569177270539867361774233647616423904439736800759032889499997716708879231215811753) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((90643176069 : Int) * 274877906944 - (22660794017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G038082P05AtanUp - q11EdgeS005G038082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((189504166058142879095025258972157660813356168991440943140419228832612550569177270539867361774233647616423904439736800759032889499997716708879231215811753 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanH0) + ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P05AtanUp - q11EdgeS005G038082P05AtanDown)) = N3.frac (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G038082P05AtanSeries.lo = N3.frac (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f68e0b9f589a960a
  have hBridge52 : q11EdgeS005G038082P05AtanSeries.hi = N3.frac (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f861fdd7429a271
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanH0) - ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanP6) / (13 : Rat))) = q11EdgeS005G038082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanH0) + ((q11EdgeS005G038082P05AtanDown * q11EdgeS005G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P05AtanUp - q11EdgeS005G038082P05AtanDown)) = q11EdgeS005G038082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_18ad2a9cdcdb637f : q11EdgeS005G038082P05AtanShifted.lo = N3.frac (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c47d7e211c35ed17 : q11EdgeS005G038082P05AtanShifted.hi = N3.frac (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanShifted_exact : atanS q11EdgeS005G038082P05AtanReduced = q11EdgeS005G038082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P05AtanReduced q11EdgeS005G038082P05AtanRatio q11EdgeS005G038082P05AtanIndex q11EdgeS005G038082P05AtanSeries q11EdgeS005G038082P05AtanShifted
    q11EdgeS005G038082P05AtanIndex_exact q11EdgeS005G038082P05AtanRatio_exact q11EdgeS005G038082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P05AtanSeries.lo = N3.frac (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f68e0b9f589a960a
  have hBridge5 : q11EdgeS005G038082P05AtanSeries.hi = N3.frac (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f861fdd7429a271
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G038082P05AtanSeries.lo) = N3.frac (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G038082P05AtanSeries.hi) = N3.frac (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G038082P05AtanShifted.lo = N3.frac (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18ad2a9cdcdb637f
  have hBridge17 : q11EdgeS005G038082P05AtanShifted.hi = N3.frac (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c47d7e211c35ed17
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G038082P05AtanSeries.lo) = q11EdgeS005G038082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G038082P05AtanSeries.hi) = q11EdgeS005G038082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G038082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2bf155f59e3f7a4b : q11EdgeS005G038082P05AtanPositive.lo = N3.frac (65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8218bf54f83b829b : q11EdgeS005G038082P05AtanPositive.hi = N3.frac (65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P05AtanPositive_exact : atanP q11EdgeS005G038082P05AtanMagnitude = q11EdgeS005G038082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P05AtanMagnitude q11EdgeS005G038082P05AtanReduced q11EdgeS005G038082P05AtanShifted q11EdgeS005G038082P05AtanPositive
    q11EdgeS005G038082P05AtanReduced_exact q11EdgeS005G038082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P05AtanMagnitude = N3.frac (471360054828867900638507) (38858681765712500000000) := by simp only [q11EdgeS005G038082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (38858681765712500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 38858681765712500000000 < (471360054828867900638507 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P05AtanShifted.lo = N3.frac (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18ad2a9cdcdb637f
  have hBridge24 : q11EdgeS005G038082P05AtanShifted.hi = N3.frac (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c47d7e211c35ed17
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (189504166060238267916522578164784495432640339503438368746317484322236853034591151930783714379432257272705599147620611817321162139038744941222331835301033 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P05AtanShifted.hi) = N3.frac (65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (189504166058139999643077254179593167845459878729370088976003152836404375992862160345131021186505759170186767526955009833459740516579113097749806476608343 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P05AtanShifted.lo) = N3.frac (65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P05AtanPositive.lo = N3.frac (65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bf155f59e3f7a4b
  have hBridge46 : q11EdgeS005G038082P05AtanPositive.hi = N3.frac (65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8218bf54f83b829b
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P05AtanShifted.hi) = q11EdgeS005G038082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P05AtanShifted.lo) = q11EdgeS005G038082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P05AtanValue_exact : atanI q11EdgeS005G038082P05AtanArgument = q11EdgeS005G038082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P05AtanArgument q11EdgeS005G038082P05AtanMagnitude q11EdgeS005G038082P05AtanPositive q11EdgeS005G038082P05AtanValue
    q11EdgeS005G038082P05AtanMagnitude_exact q11EdgeS005G038082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P05AtanArgument = N3.frac (-471360054828867900638507) (38858681765712500000000) := by simp only [q11EdgeS005G038082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (38858681765712500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-471360054828867900638507 : Int) * 1 < (0 : Int) * 38858681765712500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P05AtanPositive.lo = N3.frac (65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bf155f59e3f7a4b
  have hBridge10 : q11EdgeS005G038082P05AtanPositive.hi = N3.frac (65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8218bf54f83b829b
  have hBridge11 : (-q11EdgeS005G038082P05AtanPositive.hi) = N3.frac (-65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-1636670161950 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (-65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40357568146278637173711207283034177785431356796089006937157522171790747848048096238482042798577907964983507893279538326868647782145480130750537044693773533912324112384 rfl
  have hInt14 : (-65411765324140789903196689906961748117166345283421151609263305273656946642850402761214114980506225751220703019141409420536511306455399821045428830948103227342750166341 : Int) * 1099511627776 < ((-1636670161950 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3585920431528822220846307471976189790332894246518376028608329467685774019182010748492703580326778235295993391834137088233056613002501372881288260906226466087675887615 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P05AtanPositive.hi)) = N3.frac (-1636670161950) 1099511627776 := root129_rdn_cert (-1636670161950 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P05AtanPositive.lo) = N3.frac (-65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1636670161948 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (-65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40417954871977141922779037389255369359928451847147246368590923342297737692143901894694379334625120578496357884874337716415667449301371097955287225188615021703947354111 rfl
  have hInt19 : (-65411765324100768611750674628051452893497153047054770582650156101615134760032052636896342562650206401769402597704771693883460097819221400568726206519270935486212133563 : Int) * 1099511627776 ≤ (-1636670161948 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3525533705830317471778477365754998215835799195460136597174928297178784175086205092280367044279565621783143400239337698686036945846610405676538080411384978296052645888 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P05AtanPositive.lo)) = N3.frac (-1636670161948) 1099511627776 := root129_rup_cert (-1636670161948 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P05AtanValue.lo = N3.frac (-818335080975) (549755813888) := by simp only [q11EdgeS005G038082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P05AtanValue.hi = N3.frac (-409167540487) (274877906944) := by simp only [q11EdgeS005G038082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1636670161950 : Int) * 549755813888 = (-818335080975 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P05AtanPositive.hi)) = q11EdgeS005G038082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1636670161948 : Int) * 274877906944 = (-409167540487 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P05AtanPositive.lo)) = q11EdgeS005G038082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P05 : EV := ⟨⟨((478795048735 : Rat) / 549755813888), ((14962345273 : Rat) / 17179869184)⟩, ⟨((27367023859 : Rat) / 1099511627776), ((6841755965 : Rat) / 274877906944)⟩, ⟨((-818335080975 : Rat) / 549755813888), ((-409167540487 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G038082P05AtU_exact : edge q11EdgeS005G038082P05U q11EdgeS005G038082Y = q11EdgeS005G038082P05 := by
  refine q11Edge082_exact q11EdgeS005G038082P05U q11EdgeS005G038082Y q11EdgeS005G038082P05LogArgument q11EdgeS005G038082P05AtanArgument q11EdgeS005G038082P05LogValue q11EdgeS005G038082P05AtanValue q11EdgeS005G038082P05
    q11EdgeS005G038082P05LogArgument_exact q11EdgeS005G038082P05AtanArgument_exact q11EdgeS005G038082P05LogValue_exact q11EdgeS005G038082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P05U = N3.frac (-471360054828867900638507) (461332354495579302222500) := by simp only [q11EdgeS005G038082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-471360054828867900638507 : Int) * 1 < (0 : Int) * 461332354495579302222500 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P05LogValue.lo = N3.frac (27367023859) (549755813888) := by simp only [q11EdgeS005G038082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P05LogValue.hi = N3.frac (6841755965) (137438953472) := by simp only [q11EdgeS005G038082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (27367023859 : Int) * (1099511627776 : Int) = (27367023859 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.lo) = N3.frac (27367023859) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (6841755965 : Int) * (274877906944 : Int) = (6841755965 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.hi) = N3.frac (6841755965) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P05AtanValue.lo = N3.frac (-818335080975) (549755813888) := by simp only [q11EdgeS005G038082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P05AtanValue.hi = N3.frac (-409167540487) (274877906944) := by simp only [q11EdgeS005G038082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((6841755965 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-268036150979 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.hi) - (1 : Rat)) = N3.frac (-268036150979) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (126810072009292267495688807383040000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-471360054828867900638507 : Int) * (-268036150979 : Int) * (126810072009292267495688807383040000 : Int) = (126341534821580154623189632753148353 : Int) * 461332354495579302222500 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.hi) - (1 : Rat))) = N3.frac (126341534821580154623189632753148353) (126810072009292267495688807383040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-818335080975 : Int) * (1585125900116153343696110092288 : Int) = (-198746390558288091662935546875 : Int) * 184532941798231720889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P05AtanValue.lo) = N3.frac (-198746390558288091662935546875) (1585125900116153343696110092288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (126810072009292267495688807383040000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1585125900116153343696110092288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9754620923791712884283754414080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((126341534821580154623189632753148353 : Int) * 1585125900116153343696110092288 + (-198746390558288091662935546875 : Int) * 126810072009292267495688807383040000) * (9754620923791712884283754414080000 : Int) = (8495524890532085176165753000242181 : Int) * 126810072009292267495688807383040000 * 1585125900116153343696110092288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P05AtanValue.lo)) = N3.frac (8495524890532085176165753000242181) (9754620923791712884283754414080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((27367023859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1072144603917 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1072144603917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (461332354495579302222500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-471360054828867900638507 : Int) * (-1072144603917 : Int) * (507240288037169069982755229532160000 : Int) = (505366139286791978547587398913231919 : Int) * 461332354495579302222500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.lo) - (1 : Rat))) = N3.frac (505366139286791978547587398913231919) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-409167540487 : Int) * (792562950058076671848055046144 : Int) = (-99373195279022612450949921875 : Int) * 184532941798231720889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P05AtanValue.hi) = N3.frac (-99373195279022612450949921875) (792562950058076671848055046144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((505366139286791978547587398913231919 : Int) * 792562950058076671848055046144 + (-99373195279022612450949921875 : Int) * 507240288037169069982755229532160000) * (507240288037169069982755229532160000 : Int) = (441767294308217506578979448913231919 : Int) * 507240288037169069982755229532160000 * 792562950058076671848055046144 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P05AtanValue.hi)) = N3.frac (441767294308217506578979448913231919) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9754620923791712884283754414080000 : Nat) := by decide +kernel
  have hInt79 : (957590097470 : Int) * 9754620923791712884283754414080000 ≤ (8495524890532085176165753000242181 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (8495524890532085176165753000242181 : Int) * 1099511627776 < ((957590097470 : Int)+1) * 9754620923791712884283754414080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P05AtanValue.lo))) = N3.frac (957590097470) 1099511627776 := root129_rdn_cert (957590097470 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (507240288037169069982755229532160000 : Nat) := by decide +kernel
  have hInt83 : ((957590097472 : Int)-1) * 507240288037169069982755229532160000 < (441767294308217506578979448913231919 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (441767294308217506578979448913231919 : Int) * 1099511627776 ≤ (957590097472 : Int) * 507240288037169069982755229532160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P05AtanValue.hi))) = N3.frac (957590097472) 1099511627776 := root129_rup_cert (957590097472 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P05.g.lo = N3.frac (478795048735) (549755813888) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (957590097470 : Int) * 549755813888 = (478795048735 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P05AtanValue.lo))) = q11EdgeS005G038082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P05.g.hi = N3.frac (14962345273) (17179869184) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (957590097472 : Int) * 17179869184 = (14962345273 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P05AtanValue.hi))) = q11EdgeS005G038082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P05.l.lo = N3.frac (27367023859) (1099511627776) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (27367023859 : Int) * 1099511627776 = (27367023859 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.lo) = q11EdgeS005G038082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P05.l.hi = N3.frac (6841755965) (274877906944) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (6841755965 : Int) * 274877906944 = (6841755965 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P05LogValue.hi) = q11EdgeS005G038082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P05.a.lo = N3.frac (-818335080975) (549755813888) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-818335080975 : Int) * 549755813888 = (-818335080975 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P05AtanValue.lo = q11EdgeS005G038082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P05.a.hi = N3.frac (-409167540487) (274877906944) := by simp only [q11EdgeS005G038082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-409167540487 : Int) * 274877906944 = (-409167540487 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P05AtanValue.hi = q11EdgeS005G038082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P05_exact : edge (q11EdgeS005G038082X - pinnedEdge 5) q11EdgeS005G038082Y = q11EdgeS005G038082P05 := by
  rw [q11EdgeS005G038082P05U_exact]
  exact q11EdgeS005G038082P05AtU_exact

end Li2Lean.P0.Q11Data
end
