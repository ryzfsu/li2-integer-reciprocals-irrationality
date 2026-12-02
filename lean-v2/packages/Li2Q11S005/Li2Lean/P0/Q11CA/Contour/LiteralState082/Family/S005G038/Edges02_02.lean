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

def q11EdgeS005G038082P02U : Rat := ((-596720843786051324610139 : Rat) / 922664708991158604445000)
def q11EdgeS005G038082P02LogArgument : Rat := ((362115754003012736290096796400708113920341599321 : Rat) / 851310165217739393686262233285359973758025000000)
def q11EdgeS005G038082P02AtanArgument : Rat := ((-596720843786051324610139 : Rat) / 77717363531425000000000)
theorem q11EdgeS005G038082P02U_exact : q11EdgeS005G038082X - pinnedEdge 2 = q11EdgeS005G038082P02U := by
  have hBridge1 : q11EdgeS005G038082X = N3.frac (-135388489290472022387639) (922664708991158604445000) := by simp only [q11EdgeS005G038082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-135388489290472022387639 : Int) * 32 - (16 : Int) * 922664708991158604445000) * (922664708991158604445000 : Int) = (-596720843786051324610139 : Int) * 922664708991158604445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082X - pinnedEdge 2) = N3.frac (-596720843786051324610139) (922664708991158604445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G038082P02U = N3.frac (-596720843786051324610139) (922664708991158604445000) := by simp only [q11EdgeS005G038082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-596720843786051324610139 : Int) * 922664708991158604445000 = (-596720843786051324610139 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G038082X - pinnedEdge 2) = q11EdgeS005G038082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G038082P02LogArgument_exact : q11EdgeS005G038082P02U ^ 2 + q11EdgeS005G038082Y ^ 2 = q11EdgeS005G038082P02LogArgument := by
  have hBridge1 : q11EdgeS005G038082P02U = N3.frac (-596720843786051324610139) (922664708991158604445000) := by simp only [q11EdgeS005G038082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-596720843786051324610139 : Int) * (-596720843786051324610139 : Int) * (851310165217739393686262233285359973758025000000 : Int) = (356075765408737067743134265775708113920341599321 : Int) * 922664708991158604445000 * 922664708991158604445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P02U * q11EdgeS005G038082P02U) = N3.frac (356075765408737067743134265775708113920341599321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02U ^ 2) = (q11EdgeS005G038082P02U * q11EdgeS005G038082P02U) := pow_two q11EdgeS005G038082P02U
  have hBridge8 : (q11EdgeS005G038082P02U ^ 2) = N3.frac (356075765408737067743134265775708113920341599321) (851310165217739393686262233285359973758025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((356075765408737067743134265775708113920341599321 : Int) * 34052406608709575747450489331414398950321 + (241599543771026741878501225000000000000 : Int) * 851310165217739393686262233285359973758025000000) * (851310165217739393686262233285359973758025000000 : Int) = (362115754003012736290096796400708113920341599321 : Int) * 851310165217739393686262233285359973758025000000 * 34052406608709575747450489331414398950321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G038082P02U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = N3.frac (362115754003012736290096796400708113920341599321) (851310165217739393686262233285359973758025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G038082P02LogArgument = N3.frac (362115754003012736290096796400708113920341599321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (362115754003012736290096796400708113920341599321 : Int) * 851310165217739393686262233285359973758025000000 = (362115754003012736290096796400708113920341599321 : Int) * 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G038082P02U ^ 2) + (q11EdgeS005G038082Y ^ 2)) = q11EdgeS005G038082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G038082P02AtanArgument_exact : q11EdgeS005G038082P02U / q11EdgeS005G038082Y = q11EdgeS005G038082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G038082P02U = N3.frac (-596720843786051324610139) (922664708991158604445000) := by simp only [q11EdgeS005G038082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082Y = N3.frac (15543472706285000000) (184532941798231720889) := by simp only [q11EdgeS005G038082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15543472706285000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-596720843786051324610139 : Int) * 184532941798231720889 * (77717363531425000000000 : Int) = (-596720843786051324610139 : Int) * 922664708991158604445000 * (15543472706285000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P02U / q11EdgeS005G038082Y) = N3.frac (-596720843786051324610139) (77717363531425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G038082P02AtanArgument = N3.frac (-596720843786051324610139) (77717363531425000000000) := by simp only [q11EdgeS005G038082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-596720843786051324610139 : Int) * 77717363531425000000000 = (-596720843786051324610139 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P02U / q11EdgeS005G038082Y) = q11EdgeS005G038082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G038082P02LogK : Int := -1
def q11EdgeS005G038082P02LogDown : Rat := ((467691445955 : Rat) / 549755813888)
def q11EdgeS005G038082P02LogUp : Rat := ((935382891911 : Rat) / 1099511627776)
def q11EdgeS005G038082P02LogY : Rat := ((-82064367933 : Rat) / 1017447259843)
theorem q11EdgeS005G038082P02LogK_exact : logRed q11EdgeS005G038082P02LogArgument = q11EdgeS005G038082P02LogK := by
  have hBridge1 : q11EdgeS005G038082P02LogArgument = N3.frac (362115754003012736290096796400708113920341599321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (851310165217739393686262233285359973758025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (337760913805091211659149268815124224635466855081 : Int) * 362115754003012736290096796400708113920341599321 + (-143670959155050580389086301172272623990217425107 : Int) * 851310165217739393686262233285359973758025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G038082P02LogArgument.num = (362115754003012736290096796400708113920341599321 : Int) ∧ q11EdgeS005G038082P02LogArgument.den = (851310165217739393686262233285359973758025000000 : Nat) := N3.canonical hInt2 (337760913805091211659149268815124224635466855081) (-143670959155050580389086301172272623990217425107) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 157 ≤ 362115754003012736290096796400708113920341599321 := by decide +kernel
  have hInt6 : (362115754003012736290096796400708113920341599321 : Nat) < 2 ^ (157 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 362115754003012736290096796400708113920341599321 = 157 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 159 ≤ 851310165217739393686262233285359973758025000000 := by decide +kernel
  have hInt9 : (851310165217739393686262233285359973758025000000 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 851310165217739393686262233285359973758025000000 = 159 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (212827541304434848421565558321339993439506250000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (362115754003012736290096796400708113920341599321 : Int) * 4 * (212827541304434848421565558321339993439506250000 : Int) = (362115754003012736290096796400708113920341599321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P02LogArgument / pow2z (-2 : Int)) = N3.frac (362115754003012736290096796400708113920341599321) (212827541304434848421565558321339993439506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (212827541304434848421565558321339993439506250000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 212827541304434848421565558321339993439506250000 < (362115754003012736290096796400708113920341599321 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G038082P02LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (157 : Int) - 159 = -2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G038082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G038082P02LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 362115754003012736290096796400708113920341599321 : Int) - (Nat.log2 851310165217739393686262233285359973758025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G038082P02LogArgument (-2) he hBridge43
theorem q11EdgeS005G038082P02LogDown_exact : rdn (q11EdgeS005G038082P02LogArgument / pow2z q11EdgeS005G038082P02LogK) = q11EdgeS005G038082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G038082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G038082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G038082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G038082P02LogArgument = N3.frac (362115754003012736290096796400708113920341599321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (425655082608869696843131116642679986879012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (362115754003012736290096796400708113920341599321 : Int) * 2 * (425655082608869696843131116642679986879012500000 : Int) = (362115754003012736290096796400708113920341599321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P02LogArgument / pow2z q11EdgeS005G038082P02LogK) = N3.frac (362115754003012736290096796400708113920341599321) (425655082608869696843131116642679986879012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (425655082608869696843131116642679986879012500000 : Nat) := by decide +kernel
  have hInt18 : (935382891910 : Int) * 425655082608869696843131116642679986879012500000 ≤ (362115754003012736290096796400708113920341599321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (362115754003012736290096796400708113920341599321 : Int) * 1099511627776 < ((935382891910 : Int)+1) * 425655082608869696843131116642679986879012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G038082P02LogArgument / pow2z q11EdgeS005G038082P02LogK)) = N3.frac (935382891910) 1099511627776 := root129_rdn_cert (935382891910 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P02LogDown = N3.frac (467691445955) (549755813888) := by simp only [q11EdgeS005G038082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (935382891910 : Int) * 549755813888 = (467691445955 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G038082P02LogArgument / pow2z q11EdgeS005G038082P02LogK)) = q11EdgeS005G038082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G038082P02LogUp_exact : rup (q11EdgeS005G038082P02LogArgument / pow2z q11EdgeS005G038082P02LogK) = q11EdgeS005G038082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G038082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G038082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G038082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G038082P02LogArgument = N3.frac (362115754003012736290096796400708113920341599321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (851310165217739393686262233285359973758025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (425655082608869696843131116642679986879012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (362115754003012736290096796400708113920341599321 : Int) * 2 * (425655082608869696843131116642679986879012500000 : Int) = (362115754003012736290096796400708113920341599321 : Int) * 851310165217739393686262233285359973758025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G038082P02LogArgument / pow2z q11EdgeS005G038082P02LogK) = N3.frac (362115754003012736290096796400708113920341599321) (425655082608869696843131116642679986879012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (425655082608869696843131116642679986879012500000 : Nat) := by decide +kernel
  have hInt25 : ((935382891911 : Int)-1) * 425655082608869696843131116642679986879012500000 < (362115754003012736290096796400708113920341599321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (362115754003012736290096796400708113920341599321 : Int) * 1099511627776 ≤ (935382891911 : Int) * 425655082608869696843131116642679986879012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G038082P02LogArgument / pow2z q11EdgeS005G038082P02LogK)) = N3.frac (935382891911) 1099511627776 := root129_rup_cert (935382891911 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G038082P02LogUp = N3.frac (935382891911) (1099511627776) := by simp only [q11EdgeS005G038082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (935382891911 : Int) * 1099511627776 = (935382891911 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G038082P02LogArgument / pow2z q11EdgeS005G038082P02LogK)) = q11EdgeS005G038082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G038082P02LogY_exact : logCoordinate q11EdgeS005G038082P02LogDown = q11EdgeS005G038082P02LogY := by
  have hBridge1 : q11EdgeS005G038082P02LogDown = N3.frac (467691445955) (549755813888) := by simp only [q11EdgeS005G038082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((467691445955 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-82064367933 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G038082P02LogDown - (1 : Rat)) = N3.frac (-82064367933) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((467691445955 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1017447259843 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G038082P02LogDown + (1 : Rat)) = N3.frac (1017447259843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-82064367933 : Int) * 549755813888 * (1017447259843 : Int) = (-82064367933 : Int) * 549755813888 * (1017447259843 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G038082P02LogDown - (1 : Rat)) / (q11EdgeS005G038082P02LogDown + (1 : Rat))) = N3.frac (-82064367933) (1017447259843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G038082P02LogDown = ((q11EdgeS005G038082P02LogDown - (1 : Rat)) / (q11EdgeS005G038082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G038082P02LogDown = N3.frac (-82064367933) (1017447259843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-82064367933 : Int) * 1017447259843 = (-82064367933 : Int) * 1017447259843 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G038082P02LogDown = q11EdgeS005G038082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G038082P02LogH0 : Rat := ((65527892119313052321477579376714892034750149654459241032268923211619398712729625377070942807605136949199567747025503235764 : Rat) / 65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695)
def q11EdgeS005G038082P02LogH1 : Rat := ((63409996371470652569520755473397984991054416092137216791517111293332516891560679414498665638284663 : Rat) / 189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165)
def q11EdgeS005G038082P02LogH2 : Rat := ((12259923586788985605139714997048819398206274328114164470157002265523640224 : Rat) / 61014650575860782639807202324936744729455586057455561852405509039490129695)
def q11EdgeS005G038082P02LogH3 : Rat := ((1692566924008765409961896712899165326707761284513 : Rat) / 11788004993106951870113793165462836597653983385211)
def q11EdgeS005G038082P02LogH4 : Rat := ((11447799236540505952463540 : Rat) / 102484693729640886878080251)
def q11EdgeS005G038082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P02LogP1 : Rat := ((6734560484242798692489 : Rat) / 1035198926562029160384649)
def q11EdgeS005G038082P02LogP2 : Rat := ((45354304915924599216065525214426367985015121 : Rat) / 1071636817555177442737617560496621508877634853201)
def q11EdgeS005G038082P02LogP3 : Rat := ((305441309677084714136386181827953508484537321536005404923694126169 : Rat) / 1109357283197468775269221860453395358717374291953737488225554709808911449)
def q11EdgeS005G038082P02LogP4 : Rat := ((2057012974406662266765066478099777484596517894450310012752593790852167642445602598644641 : Rat) / 1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401)
def q11EdgeS005G038082P02LogP5 : Rat := ((13853078293013851108708729633984983917580418222505816595927980792853803578819842613077137206224863478346801449 : Rat) / 1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249)
def q11EdgeS005G038082P02LogP6 : Rat := ((93294393657252764237860909931236058696984359087329410392022176500152765749132700480996476513032018446139809890494473271112490616561 : Rat) / 1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601)
theorem q11EdgeS005G038082P02LogH6_exact : hsum (q11EdgeS005G038082P02LogY ^ 2) 6 0 = q11EdgeS005G038082P02LogH6 := by
  have hBridge1 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge8 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G038082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G038082P02LogH5_exact : hsum (q11EdgeS005G038082P02LogY ^ 2) 5 1 = q11EdgeS005G038082P02LogH5 := by
  have hBridge1 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge8 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6734560484242798692489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1035198926562029160384649 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH6)) = q11EdgeS005G038082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 5 0 q11EdgeS005G038082P02LogH6 q11EdgeS005G038082P02LogH5 q11EdgeS005G038082P02LogH6_exact hBridge32
theorem q11EdgeS005G038082P02LogH4_exact : hsum (q11EdgeS005G038082P02LogY ^ 2) 4 2 = q11EdgeS005G038082P02LogH4 := by
  have hBridge1 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge8 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P02LogH4 = N3.frac (11447799236540505952463540) (102484693729640886878080251) := by simp only [q11EdgeS005G038082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11387188192182320764231139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6734560484242798692489 : Int) * (1 : Int) * (11387188192182320764231139 : Int) = (6734560484242798692489 : Int) * 1035198926562029160384649 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH5) = N3.frac (6734560484242798692489) (11387188192182320764231139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11387188192182320764231139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (102484693729640886878080251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11387188192182320764231139 + (6734560484242798692489 : Int) * 9) * (102484693729640886878080251 : Int) = (11447799236540505952463540 : Int) * 9 * 11387188192182320764231139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH5)) = N3.frac (11447799236540505952463540) (102484693729640886878080251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102484693729640886878080251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (102484693729640886878080251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11447799236540505952463540 : Int) * 102484693729640886878080251 = (11447799236540505952463540 : Int) * 102484693729640886878080251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH5)) = q11EdgeS005G038082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 4 1 q11EdgeS005G038082P02LogH5 q11EdgeS005G038082P02LogH4 q11EdgeS005G038082P02LogH5_exact hBridge32
theorem q11EdgeS005G038082P02LogH3_exact : hsum (q11EdgeS005G038082P02LogY ^ 2) 3 3 = q11EdgeS005G038082P02LogH3 := by
  have hBridge1 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge8 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P02LogH3 = N3.frac (1692566924008765409961896712899165326707761284513) (11788004993106951870113793165462836597653983385211) := by simp only [q11EdgeS005G038082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P02LogH4 = N3.frac (11447799236540505952463540) (102484693729640886878080251) := by simp only [q11EdgeS005G038082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (102484693729640886878080251 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11788004993106951870113793165462836597653983385211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6734560484242798692489 : Int) * (11447799236540505952463540 : Int) * (11788004993106951870113793165462836597653983385211 : Int) = (8566210707772285659926260690188669900049372340 : Int) * 1035198926562029160384649 * 102484693729640886878080251 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH4) = N3.frac (8566210707772285659926260690188669900049372340) (11788004993106951870113793165462836597653983385211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11788004993106951870113793165462836597653983385211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11788004993106951870113793165462836597653983385211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11788004993106951870113793165462836597653983385211 + (8566210707772285659926260690188669900049372340 : Int) * 7) * (11788004993106951870113793165462836597653983385211 : Int) = (1692566924008765409961896712899165326707761284513 : Int) * 7 * 11788004993106951870113793165462836597653983385211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH4)) = N3.frac (1692566924008765409961896712899165326707761284513) (11788004993106951870113793165462836597653983385211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11788004993106951870113793165462836597653983385211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11788004993106951870113793165462836597653983385211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1692566924008765409961896712899165326707761284513 : Int) * 11788004993106951870113793165462836597653983385211 = (1692566924008765409961896712899165326707761284513 : Int) * 11788004993106951870113793165462836597653983385211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH4)) = q11EdgeS005G038082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 3 2 q11EdgeS005G038082P02LogH4 q11EdgeS005G038082P02LogH3 q11EdgeS005G038082P02LogH4_exact hBridge32
theorem q11EdgeS005G038082P02LogH2_exact : hsum (q11EdgeS005G038082P02LogY ^ 2) 2 4 = q11EdgeS005G038082P02LogH2 := by
  have hBridge1 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge8 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P02LogH2 = N3.frac (12259923586788985605139714997048819398206274328114164470157002265523640224) (61014650575860782639807202324936744729455586057455561852405509039490129695) := by simp only [q11EdgeS005G038082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P02LogH3 = N3.frac (1692566924008765409961896712899165326707761284513) (11788004993106951870113793165462836597653983385211) := by simp only [q11EdgeS005G038082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11788004993106951870113793165462836597653983385211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12202930115172156527961440464987348945891117211491112370481101807898025939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6734560484242798692489 : Int) * (1692566924008765409961896712899165326707761284513 : Int) * (12202930115172156527961440464987348945891117211491112370481101807898025939 : Int) = (11398694323365815435654906412294090463031423324610419935180091525122857 : Int) * 1035198926562029160384649 * 11788004993106951870113793165462836597653983385211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH3) = N3.frac (11398694323365815435654906412294090463031423324610419935180091525122857) (12202930115172156527961440464987348945891117211491112370481101807898025939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12202930115172156527961440464987348945891117211491112370481101807898025939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61014650575860782639807202324936744729455586057455561852405509039490129695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12202930115172156527961440464987348945891117211491112370481101807898025939 + (11398694323365815435654906412294090463031423324610419935180091525122857 : Int) * 5) * (61014650575860782639807202324936744729455586057455561852405509039490129695 : Int) = (12259923586788985605139714997048819398206274328114164470157002265523640224 : Int) * 5 * 12202930115172156527961440464987348945891117211491112370481101807898025939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH3)) = N3.frac (12259923586788985605139714997048819398206274328114164470157002265523640224) (61014650575860782639807202324936744729455586057455561852405509039490129695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61014650575860782639807202324936744729455586057455561852405509039490129695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61014650575860782639807202324936744729455586057455561852405509039490129695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12259923586788985605139714997048819398206274328114164470157002265523640224 : Int) * 61014650575860782639807202324936744729455586057455561852405509039490129695 = (12259923586788985605139714997048819398206274328114164470157002265523640224 : Int) * 61014650575860782639807202324936744729455586057455561852405509039490129695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH3)) = q11EdgeS005G038082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 2 3 q11EdgeS005G038082P02LogH3 q11EdgeS005G038082P02LogH2 q11EdgeS005G038082P02LogH3_exact hBridge32
theorem q11EdgeS005G038082P02LogH1_exact : hsum (q11EdgeS005G038082P02LogY ^ 2) 1 5 = q11EdgeS005G038082P02LogH1 := by
  have hBridge1 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge8 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P02LogH1 = N3.frac (63409996371470652569520755473397984991054416092137216791517111293332516891560679414498665638284663) (189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165) := by simp only [q11EdgeS005G038082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P02LogH2 = N3.frac (12259923586788985605139714997048819398206274328114164470157002265523640224) (61014650575860782639807202324936744729455586057455561852405509039490129695) := by simp only [q11EdgeS005G038082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61014650575860782639807202324936744729455586057455561852405509039490129695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63162300780688376548561636967186919828122029511893516134956576360813210483667678637302745097052055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6734560484242798692489 : Int) * (12259923586788985605139714997048819398206274328114164470157002265523640224 : Int) * (63162300780688376548561636967186919828122029511893516134956576360813210483667678637302745097052055 : Int) = (82565196927425340319706168737021720977462193414566885520178310839768802631000259065306847077536 : Int) * 1035198926562029160384649 * 61014650575860782639807202324936744729455586057455561852405509039490129695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH2) = N3.frac (82565196927425340319706168737021720977462193414566885520178310839768802631000259065306847077536) (63162300780688376548561636967186919828122029511893516134956576360813210483667678637302745097052055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63162300780688376548561636967186919828122029511893516134956576360813210483667678637302745097052055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63162300780688376548561636967186919828122029511893516134956576360813210483667678637302745097052055 + (82565196927425340319706168737021720977462193414566885520178310839768802631000259065306847077536 : Int) * 3) * (189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165 : Int) = (63409996371470652569520755473397984991054416092137216791517111293332516891560679414498665638284663 : Int) * 3 * 63162300780688376548561636967186919828122029511893516134956576360813210483667678637302745097052055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH2)) = N3.frac (63409996371470652569520755473397984991054416092137216791517111293332516891560679414498665638284663) (189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63409996371470652569520755473397984991054416092137216791517111293332516891560679414498665638284663 : Int) * 189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165 = (63409996371470652569520755473397984991054416092137216791517111293332516891560679414498665638284663 : Int) * 189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH2)) = q11EdgeS005G038082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 1 4 q11EdgeS005G038082P02LogH2 q11EdgeS005G038082P02LogH1 q11EdgeS005G038082P02LogH2_exact hBridge32
theorem q11EdgeS005G038082P02LogH0_exact : hsum (q11EdgeS005G038082P02LogY ^ 2) 0 6 = q11EdgeS005G038082P02LogH0 := by
  have hBridge1 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge6 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge8 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G038082P02LogH0 = N3.frac (65527892119313052321477579376714892034750149654459241032268923211619398712729625377070942807605136949199567747025503235764) (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695) := by simp only [q11EdgeS005G038082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G038082P02LogH1 = N3.frac (63409996371470652569520755473397984991054416092137216791517111293332516891560679414498665638284663) (189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165) := by simp only [q11EdgeS005G038082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6734560484242798692489 : Int) * (63409996371470652569520755473397984991054416092137216791517111293332516891560679414498665638284663 : Int) * (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 : Int) = (142346151956428501990037617138296003509422895028518753966170893772154397086286165172617803279588434356489200265727332069 : Int) * 1035198926562029160384649 * 189486902342065129645684910901560759484366088535680548404869729082439631451003035911908235291156165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH1) = N3.frac (142346151956428501990037617138296003509422895028518753966170893772154397086286165172617803279588434356489200265727332069) (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 + (142346151956428501990037617138296003509422895028518753966170893772154397086286165172617803279588434356489200265727332069 : Int) * 1) * (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 : Int) = (65527892119313052321477579376714892034750149654459241032268923211619398712729625377070942807605136949199567747025503235764 : Int) * 1 * 65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH1)) = N3.frac (65527892119313052321477579376714892034750149654459241032268923211619398712729625377070942807605136949199567747025503235764) (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65527892119313052321477579376714892034750149654459241032268923211619398712729625377070942807605136949199567747025503235764 : Int) * 65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 = (65527892119313052321477579376714892034750149654459241032268923211619398712729625377070942807605136949199567747025503235764 : Int) * 65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G038082P02LogY ^ 2) * q11EdgeS005G038082P02LogH1)) = q11EdgeS005G038082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 0 5 q11EdgeS005G038082P02LogH1 q11EdgeS005G038082P02LogH0 q11EdgeS005G038082P02LogH1_exact hBridge32
theorem q11EdgeS005G038082P02LogP0_exact : (q11EdgeS005G038082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P02LogP0 := by
  have hBridge1 : q11EdgeS005G038082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G038082P02LogP1_exact : (q11EdgeS005G038082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P02LogP1 := by
  have hBridge1 : q11EdgeS005G038082P02LogP1 = N3.frac (6734560484242798692489) (1035198926562029160384649) := by simp only [q11EdgeS005G038082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge10 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6734560484242798692489 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1 * 1035198926562029160384649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P02LogP0 * (q11EdgeS005G038082P02LogY ^ 2)) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6734560484242798692489 : Int) * 1035198926562029160384649 = (6734560484242798692489 : Int) * 1035198926562029160384649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P02LogP0 * (q11EdgeS005G038082P02LogY ^ 2)) = q11EdgeS005G038082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 0 q11EdgeS005G038082P02LogP0 q11EdgeS005G038082P02LogP1 q11EdgeS005G038082P02LogP0_exact hBridge19
theorem q11EdgeS005G038082P02LogP2_exact : (q11EdgeS005G038082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P02LogP2 := by
  have hBridge1 : q11EdgeS005G038082P02LogP2 = N3.frac (45354304915924599216065525214426367985015121) (1071636817555177442737617560496621508877634853201) := by simp only [q11EdgeS005G038082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P02LogP1 = N3.frac (6734560484242798692489) (1035198926562029160384649) := by simp only [q11EdgeS005G038082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge10 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge9.trans hBridge8
  have hInt11 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1071636817555177442737617560496621508877634853201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6734560484242798692489 : Int) * (6734560484242798692489 : Int) * (1071636817555177442737617560496621508877634853201 : Int) = (45354304915924599216065525214426367985015121 : Int) * 1035198926562029160384649 * 1035198926562029160384649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P02LogP1 * (q11EdgeS005G038082P02LogY ^ 2)) = N3.frac (45354304915924599216065525214426367985015121) (1071636817555177442737617560496621508877634853201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1071636817555177442737617560496621508877634853201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1071636817555177442737617560496621508877634853201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45354304915924599216065525214426367985015121 : Int) * 1071636817555177442737617560496621508877634853201 = (45354304915924599216065525214426367985015121 : Int) * 1071636817555177442737617560496621508877634853201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P02LogP1 * (q11EdgeS005G038082P02LogY ^ 2)) = q11EdgeS005G038082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 1 q11EdgeS005G038082P02LogP1 q11EdgeS005G038082P02LogP2 q11EdgeS005G038082P02LogP1_exact hBridge19
theorem q11EdgeS005G038082P02LogP3_exact : (q11EdgeS005G038082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P02LogP3 := by
  have hBridge1 : q11EdgeS005G038082P02LogP3 = N3.frac (305441309677084714136386181827953508484537321536005404923694126169) (1109357283197468775269221860453395358717374291953737488225554709808911449) := by simp only [q11EdgeS005G038082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P02LogP2 = N3.frac (45354304915924599216065525214426367985015121) (1071636817555177442737617560496621508877634853201) := by simp only [q11EdgeS005G038082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge10 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge9.trans hBridge8
  have hInt11 : (1071636817555177442737617560496621508877634853201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1109357283197468775269221860453395358717374291953737488225554709808911449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45354304915924599216065525214426367985015121 : Int) * (6734560484242798692489 : Int) * (1109357283197468775269221860453395358717374291953737488225554709808911449 : Int) = (305441309677084714136386181827953508484537321536005404923694126169 : Int) * 1071636817555177442737617560496621508877634853201 * 1035198926562029160384649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P02LogP2 * (q11EdgeS005G038082P02LogY ^ 2)) = N3.frac (305441309677084714136386181827953508484537321536005404923694126169) (1109357283197468775269221860453395358717374291953737488225554709808911449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1109357283197468775269221860453395358717374291953737488225554709808911449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1109357283197468775269221860453395358717374291953737488225554709808911449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (305441309677084714136386181827953508484537321536005404923694126169 : Int) * 1109357283197468775269221860453395358717374291953737488225554709808911449 = (305441309677084714136386181827953508484537321536005404923694126169 : Int) * 1109357283197468775269221860453395358717374291953737488225554709808911449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P02LogP2 * (q11EdgeS005G038082P02LogY ^ 2)) = q11EdgeS005G038082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 2 q11EdgeS005G038082P02LogP2 q11EdgeS005G038082P02LogP3 q11EdgeS005G038082P02LogP2_exact hBridge19
theorem q11EdgeS005G038082P02LogP4_exact : (q11EdgeS005G038082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P02LogP4 := by
  have hBridge1 : q11EdgeS005G038082P02LogP4 = N3.frac (2057012974406662266765066478099777484596517894450310012752593790852167642445602598644641) (1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401) := by simp only [q11EdgeS005G038082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P02LogP3 = N3.frac (305441309677084714136386181827953508484537321536005404923694126169) (1109357283197468775269221860453395358717374291953737488225554709808911449) := by simp only [q11EdgeS005G038082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge10 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge9.trans hBridge8
  have hInt11 : (1109357283197468775269221860453395358717374291953737488225554709808911449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (305441309677084714136386181827953508484537321536005404923694126169 : Int) * (6734560484242798692489 : Int) * (1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401 : Int) = (2057012974406662266765066478099777484596517894450310012752593790852167642445602598644641 : Int) * 1109357283197468775269221860453395358717374291953737488225554709808911449 * 1035198926562029160384649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P02LogP3 * (q11EdgeS005G038082P02LogY ^ 2)) = N3.frac (2057012974406662266765066478099777484596517894450310012752593790852167642445602598644641) (1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2057012974406662266765066478099777484596517894450310012752593790852167642445602598644641 : Int) * 1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401 = (2057012974406662266765066478099777484596517894450310012752593790852167642445602598644641 : Int) * 1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P02LogP3 * (q11EdgeS005G038082P02LogY ^ 2)) = q11EdgeS005G038082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 3 q11EdgeS005G038082P02LogP3 q11EdgeS005G038082P02LogP4 q11EdgeS005G038082P02LogP3_exact hBridge19
theorem q11EdgeS005G038082P02LogP5_exact : (q11EdgeS005G038082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P02LogP5 := by
  have hBridge1 : q11EdgeS005G038082P02LogP5 = N3.frac (13853078293013851108708729633984983917580418222505816595927980792853803578819842613077137206224863478346801449) (1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249) := by simp only [q11EdgeS005G038082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P02LogP4 = N3.frac (2057012974406662266765066478099777484596517894450310012752593790852167642445602598644641) (1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401) := by simp only [q11EdgeS005G038082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge10 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge9.trans hBridge8
  have hInt11 : (1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2057012974406662266765066478099777484596517894450310012752593790852167642445602598644641 : Int) * (6734560484242798692489 : Int) * (1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249 : Int) = (13853078293013851108708729633984983917580418222505816595927980792853803578819842613077137206224863478346801449 : Int) * 1148405468739788664519302490312489451420400536579882111544665024742058372430321429769140819946401 * 1035198926562029160384649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P02LogP4 * (q11EdgeS005G038082P02LogY ^ 2)) = N3.frac (13853078293013851108708729633984983917580418222505816595927980792853803578819842613077137206224863478346801449) (1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13853078293013851108708729633984983917580418222505816595927980792853803578819842613077137206224863478346801449 : Int) * 1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249 = (13853078293013851108708729633984983917580418222505816595927980792853803578819842613077137206224863478346801449 : Int) * 1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P02LogP4 * (q11EdgeS005G038082P02LogY ^ 2)) = q11EdgeS005G038082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 4 q11EdgeS005G038082P02LogP4 q11EdgeS005G038082P02LogP5 q11EdgeS005G038082P02LogP4_exact hBridge19
theorem q11EdgeS005G038082P02LogP6_exact : (q11EdgeS005G038082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P02LogP6 := by
  have hBridge1 : q11EdgeS005G038082P02LogP6 = N3.frac (93294393657252764237860909931236058696984359087329410392022176500152765749132700480996476513032018446139809890494473271112490616561) (1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601) := by simp only [q11EdgeS005G038082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G038082P02LogP5 = N3.frac (13853078293013851108708729633984983917580418222505816595927980792853803578819842613077137206224863478346801449) (1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249) := by simp only [q11EdgeS005G038082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge8 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge10 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge9.trans hBridge8
  have hInt11 : (1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13853078293013851108708729633984983917580418222505816595927980792853803578819842613077137206224863478346801449 : Int) * (6734560484242798692489 : Int) * (1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601 : Int) = (93294393657252764237860909931236058696984359087329410392022176500152765749132700480996476513032018446139809890494473271112490616561 : Int) * 1188828108497393160354318941083210836931649577444194950514595496688131714829878894761787727351373609360783246304723198249 * 1035198926562029160384649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G038082P02LogP5 * (q11EdgeS005G038082P02LogY ^ 2)) = N3.frac (93294393657252764237860909931236058696984359087329410392022176500152765749132700480996476513032018446139809890494473271112490616561) (1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (93294393657252764237860909931236058696984359087329410392022176500152765749132700480996476513032018446139809890494473271112490616561 : Int) * 1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601 = (93294393657252764237860909931236058696984359087329410392022176500152765749132700480996476513032018446139809890494473271112490616561 : Int) * 1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G038082P02LogP5 * (q11EdgeS005G038082P02LogY ^ 2)) = q11EdgeS005G038082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02LogY ^ 2) 5 q11EdgeS005G038082P02LogP5 q11EdgeS005G038082P02LogP6 q11EdgeS005G038082P02LogP5_exact hBridge19
def q11EdgeS005G038082P02LogPositive : QI := ⟨((-469938202399 : Rat) / 549755813888), ((-234969101199 : Rat) / 274877906944)⟩
theorem q11EdgeS005G038082P02LogPositive_exact : logPos q11EdgeS005G038082P02LogArgument q11EdgeS005G038082P02LogK = q11EdgeS005G038082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G038082P02LogArgument q11EdgeS005G038082P02LogK q11EdgeS005G038082P02LogDown q11EdgeS005G038082P02LogUp q11EdgeS005G038082P02LogY q11EdgeS005G038082P02LogH0 q11EdgeS005G038082P02LogP6 q11EdgeS005G038082P02LogPositive
    q11EdgeS005G038082P02LogDown_exact q11EdgeS005G038082P02LogUp_exact q11EdgeS005G038082P02LogY_exact q11EdgeS005G038082P02LogH0_exact q11EdgeS005G038082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P02LogDown = N3.frac (467691445955) (549755813888) := by simp only [q11EdgeS005G038082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P02LogUp = N3.frac (935382891911) (1099511627776) := by simp only [q11EdgeS005G038082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P02LogY = N3.frac (-82064367933) (1017447259843) := by simp only [q11EdgeS005G038082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G038082P02LogH0 = N3.frac (65527892119313052321477579376714892034750149654459241032268923211619398712729625377070942807605136949199567747025503235764) (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695) := by simp only [q11EdgeS005G038082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P02LogP6 = N3.frac (93294393657252764237860909931236058696984359087329410392022176500152765749132700480996476513032018446139809890494473271112490616561) (1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601) := by simp only [q11EdgeS005G038082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (467691445955 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G038082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1017447259843 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-82064367933 : Int) * 1 < (0 : Int) * 1017447259843 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G038082P02LogY) = N3.frac (82064367933) (1017447259843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-82064367933) (1017447259843))
  have hInt18 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-82064367933 : Int) * (65527892119313052321477579376714892034750149654459241032268923211619398712729625377070942807605136949199567747025503235764 : Int) * (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 : Int) = (-5377505048753237460919015872180943712780107302970355970224047640240058356721670547693203712406507989179966457436460763874218940355812 : Int) * 1017447259843 * 65385545967356623819487541759576596031240726759430722278302752317847244315643339211898325004325548514843078546759775903695 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0) = N3.frac (-5377505048753237460919015872180943712780107302970355970224047640240058356721670547693203712406507989179966457436460763874218940355812) (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-5377505048753237460919015872180943712780107302970355970224047640240058356721670547693203712406507989179966457436460763874218940355812 : Int) * (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 : Int) = (-10755010097506474921838031744361887425560214605940711940448095280480116713443341095386407424813015978359932914872921527748437880711624 : Int) * 1 * 66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) = N3.frac (-10755010097506474921838031744361887425560214605940711940448095280480116713443341095386407424813015978359932914872921527748437880711624) (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1252145463546557141513815763891642196827395246863161276011330282844779208424765005701283438925797890062018242746454776397766029256453243244402071202588362643 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (82064367933 : Int) * (93294393657252764237860909931236058696984359087329410392022176500152765749132700480996476513032018446139809890494473271112490616561 : Int) * (1252145463546557141513815763891642196827395246863161276011330282844779208424765005701283438925797890062018242746454776397766029256453243244402071202588362643 : Int) = (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413 : Int) * 1017447259843 * 1230673581783268937058997030479894093589419681130892392347570318724282326402330997428259235296416828527854785146630575884382478626264414323279601 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) = N3.frac (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413) (1252145463546557141513815763891642196827395246863161276011330282844779208424765005701283438925797890062018242746454776397766029256453243244402071202588362643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1017447259843 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-82064367933 : Int) * (-82064367933 : Int) * (1035198926562029160384649 : Int) = (6734560484242798692489 : Int) * 1017447259843 * 1017447259843 := by decide +kernel
  have hBridge37 : (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) = N3.frac (6734560484242798692489) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G038082P02LogY ^ 2) = (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogY) := pow_two q11EdgeS005G038082P02LogY
  have hBridge39 : (q11EdgeS005G038082P02LogY ^ 2) = N3.frac (6734560484242798692489) (1035198926562029160384649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1035198926562029160384649 - (6734560484242798692489 : Int) * 1) * (1035198926562029160384649 : Int) = (1028464366077786361692160 : Int) * 1 * 1035198926562029160384649 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2)) = N3.frac (1028464366077786361692160) (1035198926562029160384649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1252145463546557141513815763891642196827395246863161276011330282844779208424765005701283438925797890062018242746454776397766029256453243244402071202588362643 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1035198926562029160384649 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1243999541885558161701165055573234053646355441467660046119928611437683722492467187870917671603528911880582250370655800358804335307438099167176900817841029120 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1028464366077786361692160 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413 : Int) * 1035198926562029160384649 * (1243999541885558161701165055573234053646355441467660046119928611437683722492467187870917671603528911880582250370655800358804335307438099167176900817841029120 : Int) = (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413 : Int) * 1252145463546557141513815763891642196827395246863161276011330282844779208424765005701283438925797890062018242746454776397766029256453243244402071202588362643 * (1028464366077786361692160 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))) = N3.frac (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413) (1243999541885558161701165055573234053646355441467660046119928611437683722492467187870917671603528911880582250370655800358804335307438099167176900817841029120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1243999541885558161701165055573234053646355441467660046119928611437683722492467187870917671603528911880582250370655800358804335307438099167176900817841029120 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413 : Int) * (621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560 : Int) = (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413 : Int) * 1 * 1243999541885558161701165055573234053646355441467660046119928611437683722492467187870917671603528911880582250370655800358804335307438099167176900817841029120 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2)))) = N3.frac (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413) (621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G038082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G038082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G038082P02LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G038082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((935382891911 : Int) * 549755813888 - (467691445955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G038082P02LogUp - q11EdgeS005G038082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (935382891910 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (467691445955 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (935382891910 : Int) = (1 : Int) * 1099511627776 * (467691445955 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P02LogUp - q11EdgeS005G038082P02LogDown) / q11EdgeS005G038082P02LogDown) = N3.frac (1) (935382891910) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-10755010097506474921838031744361887425560214605940711940448095280480116713443341095386407424813015978359932914872921527748437880711624 : Int) * 621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560 - (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413 : Int) * 66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885) * (6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160 : Int) = (-1106114464209303019282971176240786791181252611588780809246270094100061074403050815822738778754068722365559413241479138147051242511533747385577292678560689327 : Int) * 66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 * 621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) = N3.frac (-1106114464209303019282971176240786791181252611588780809246270094100061074403050815822738778754068722365559413241479138147051242511533747385577292678560689327) (6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G038082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1106114464209303019282971176240786791181252611588780809246270094100061074403050815822738778754068722365559413241479138147051242511533747385577292678560689327 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160) * (652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 : Int) = (-557768414223328904081969490018431869268957420007015870063448383971623701567755404629337056588475116548567626129659121308550096064987305610323405785366183668277545593198463 : Int) * 6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) + ((q11EdgeS005G038082P02LogK : Rat) * L2.hi)) = N3.frac (-557768414223328904081969490018431869268957420007015870063448383971623701567755404629337056588475116548567626129659121308550096064987305610323405785366183668277545593198463) (652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-10755010097506474921838031744361887425560214605940711940448095280480116713443341095386407424813015978359932914872921527748437880711624 : Int) * 621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560 + (7656145447174932338397122041475129650386109001688792812782861660204002799144386307914380923042052431173660302412210893823609490189471927138413 : Int) * 66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885) * (6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160 : Int) = (-1106114464209134584083133327729342054496340158736472314848232940658179851446526327761157602255294605985252488087993317620398173871869627976793124296163644241 : Int) * 66526344577825515631113344027757242335859226264886673440649469398558795713599873260840505917972480458745048480535152539587216808819885 * 621999770942779080850582527786617026823177720733830023059964305718841861246233593935458835801764455940291125185327900179402167653719049583588450408920514560 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) = N3.frac (-1106114464209134584083133327729342054496340158736472314848232940658179851446526327761157602255294605985252488087993317620398173871869627976793124296163644241) (6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (935382891910 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1368399496074113977871281561130557459010990985614426050731921472581452094741713906658009438763881803068640475407721380394684768838181909083894590899625132032 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1106114464209134584083133327729342054496340158736472314848232940658179851446526327761157602255294605985252488087993317620398173871869627976793124296163644241 : Int) * 935382891910 + (1 : Int) * 6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160) * (1368399496074113977871281561130557459010990985614426050731921472581452094741713906658009438763881803068640475407721380394684768838181909083894590899625132032 : Int) = (-221222892840363987028291625461746971602405750674348993402324719354298005396804463928561471488063440363054791955143321134699369953966125574706885260233786333 : Int) * 6841997480370569889356407805652787295054954928072130253659607362907260473708569533290047193819409015343202377038606901973423844190909545419472954498125660160 * 935382891910 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) + ((q11EdgeS005G038082P02LogUp - q11EdgeS005G038082P02LogDown) / q11EdgeS005G038082P02LogDown)) = N3.frac (-221222892840363987028291625461746971602405750674348993402324719354298005396804463928561471488063440363054791955143321134699369953966125574706885260233786333) (1368399496074113977871281561130557459010990985614426050731921472581452094741713906658009438763881803068640475407721380394684768838181909083894590899625132032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G038082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1368399496074113977871281561130557459010990985614426050731921472581452094741713906658009438763881803068640475407721380394684768838181909083894590899625132032 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-221222892840363987028291625461746971602405750674348993402324719354298005396804463928561471488063440363054791955143321134699369953966125574706885260233786333 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1368399496074113977871281561130557459010990985614426050731921472581452094741713906658009438763881803068640475407721380394684768838181909083894590899625132032) * (652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 : Int) = (-557768414222615261565990195583653417057712811507232484831505114980473496177522545633628716726847529222176835127425430904716936130109745336769911310804238019376610138400897 : Int) * 1368399496074113977871281561130557459010990985614426050731921472581452094741713906658009438763881803068640475407721380394684768838181909083894590899625132032 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) + ((q11EdgeS005G038082P02LogUp - q11EdgeS005G038082P02LogDown) / q11EdgeS005G038082P02LogDown)) + ((q11EdgeS005G038082P02LogK : Rat) * L2.lo)) = N3.frac (-557768414222615261565990195583653417057712811507232484831505114980473496177522545633628716726847529222176835127425430904716936130109745336769911310804238019376610138400897) (652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-939876404798 : Int) * 652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 ≤ (-557768414223328904081969490018431869268957420007015870063448383971623701567755404629337056588475116548567626129659121308550096064987305610323405785366183668277545593198463 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-557768414223328904081969490018431869268957420007015870063448383971623701567755404629337056588475116548567626129659121308550096064987305610323405785366183668277545593198463 : Int) * 1099511627776 < ((-939876404798 : Int)+1) * 652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) + ((q11EdgeS005G038082P02LogK : Rat) * L2.hi))) = N3.frac (-939876404798) 1099511627776 := root129_rdn_cert (-939876404798 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-939876404796 : Int)-1) * 652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 < (-557768414222615261565990195583653417057712811507232484831505114980473496177522545633628716726847529222176835127425430904716936130109745336769911310804238019376610138400897 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-557768414222615261565990195583653417057712811507232484831505114980473496177522545633628716726847529222176835127425430904716936130109745336769911310804238019376610138400897 : Int) * 1099511627776 ≤ (-939876404796 : Int) * 652503726994568814216271191182402352815146916205609345785103546419836089487893060044293136007252599272079694465504350850431808871355967084834380578816000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) + ((q11EdgeS005G038082P02LogUp - q11EdgeS005G038082P02LogDown) / q11EdgeS005G038082P02LogDown)) + ((q11EdgeS005G038082P02LogK : Rat) * L2.lo))) = N3.frac (-939876404796) 1099511627776 := root129_rup_cert (-939876404796 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G038082P02LogPositive.lo = N3.frac (-469938202399) (549755813888) := by simp only [q11EdgeS005G038082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G038082P02LogPositive.hi = N3.frac (-234969101199) (274877906944) := by simp only [q11EdgeS005G038082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-939876404798 : Int) * 549755813888 = (-469938202399 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) + ((q11EdgeS005G038082P02LogK : Rat) * L2.hi))) = q11EdgeS005G038082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-939876404796 : Int) * 274877906944 = (-234969101199 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G038082P02LogY * q11EdgeS005G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G038082P02LogY) * q11EdgeS005G038082P02LogP6) / ((1 : Rat) - (q11EdgeS005G038082P02LogY ^ 2))))) + ((q11EdgeS005G038082P02LogUp - q11EdgeS005G038082P02LogDown) / q11EdgeS005G038082P02LogDown)) + ((q11EdgeS005G038082P02LogK : Rat) * L2.lo))) = q11EdgeS005G038082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G038082P02LogValue : QI := ⟨((-469938202399 : Rat) / 549755813888), ((-234969101199 : Rat) / 274877906944)⟩
theorem q11EdgeS005G038082P02LogValue_exact : logI q11EdgeS005G038082P02LogArgument = q11EdgeS005G038082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G038082P02LogArgument q11EdgeS005G038082P02LogK q11EdgeS005G038082P02LogPositive q11EdgeS005G038082P02LogValue q11EdgeS005G038082P02LogK_exact q11EdgeS005G038082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P02LogArgument = N3.frac (362115754003012736290096796400708113920341599321) (851310165217739393686262233285359973758025000000) := by simp only [q11EdgeS005G038082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (851310165217739393686262233285359973758025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 851310165217739393686262233285359973758025000000 < (362115754003012736290096796400708113920341599321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G038082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P02LogPositive.lo = N3.frac (-469938202399) (549755813888) := by simp only [q11EdgeS005G038082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G038082P02LogPositive.hi = N3.frac (-234969101199) (274877906944) := by simp only [q11EdgeS005G038082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G038082P02LogValue.lo = N3.frac (-469938202399) (549755813888) := by simp only [q11EdgeS005G038082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G038082P02LogValue.hi = N3.frac (-234969101199) (274877906944) := by simp only [q11EdgeS005G038082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-469938202399 : Int) * 549755813888 = (-469938202399 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G038082P02LogPositive.lo = q11EdgeS005G038082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-234969101199 : Int) * 274877906944 = (-234969101199 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G038082P02LogPositive.hi = q11EdgeS005G038082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G038082P02AtanMagnitude : Rat := ((596720843786051324610139 : Rat) / 77717363531425000000000)
def q11EdgeS005G038082P02AtanReduced : Rat := ((77717363531425000000000 : Rat) / 596720843786051324610139)
def q11EdgeS005G038082P02AtanRatio : Rat := ((-285851389660351324610139 : Rat) / 2464600738675630298440556)
def q11EdgeS005G038082P02AtanDown : Rat := ((-31881119913 : Rat) / 274877906944)
def q11EdgeS005G038082P02AtanUp : Rat := ((-127524479651 : Rat) / 1099511627776)
def q11EdgeS005G038082P02AtanIndex : Nat := 1
theorem q11EdgeS005G038082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G038082P02AtanArgument = q11EdgeS005G038082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G038082P02AtanArgument = N3.frac (-596720843786051324610139) (77717363531425000000000) := by simp only [q11EdgeS005G038082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-596720843786051324610139 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G038082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G038082P02AtanArgument) = N3.frac (596720843786051324610139) (77717363531425000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-596720843786051324610139) (77717363531425000000000))
  have hBridge8 : q11EdgeS005G038082P02AtanMagnitude = N3.frac (596720843786051324610139) (77717363531425000000000) := by simp only [q11EdgeS005G038082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (596720843786051324610139 : Int) * 77717363531425000000000 = (596720843786051324610139 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G038082P02AtanArgument) = q11EdgeS005G038082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G038082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G038082P02AtanMagnitude = q11EdgeS005G038082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G038082P02AtanMagnitude = N3.frac (596720843786051324610139) (77717363531425000000000) := by simp only [q11EdgeS005G038082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 77717363531425000000000 < (596720843786051324610139 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (77717363531425000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 77717363531425000000000 * (596720843786051324610139 : Int) = (77717363531425000000000 : Int) * 1 * (596720843786051324610139 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G038082P02AtanMagnitude) = N3.frac (77717363531425000000000) (596720843786051324610139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G038082P02AtanReduced = N3.frac (77717363531425000000000) (596720843786051324610139) := by simp only [q11EdgeS005G038082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (77717363531425000000000 : Int) * 596720843786051324610139 = (77717363531425000000000 : Int) * 596720843786051324610139 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G038082P02AtanMagnitude) = q11EdgeS005G038082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G038082P02AtanIndex_exact : atIdx q11EdgeS005G038082P02AtanReduced = q11EdgeS005G038082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G038082P02AtanReduced = N3.frac (77717363531425000000000) (596720843786051324610139) := by simp only [q11EdgeS005G038082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (596720843786051324610139 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 596720843786051324610139 ≤ (77717363531425000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G038082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (596720843786051324610139 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (77717363531425000000000 : Int) * 8 < (3 : Int) * 596720843786051324610139 := by decide +kernel
  have hBridge25 : q11EdgeS005G038082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G038082P02AtanIndex]
theorem q11EdgeS005G038082P02AtanRatio_exact : (q11EdgeS005G038082P02AtanReduced - (q11EdgeS005G038082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G038082P02AtanReduced * ((q11EdgeS005G038082P02AtanIndex : Rat) / 4)) = q11EdgeS005G038082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G038082P02AtanReduced = N3.frac (77717363531425000000000) (596720843786051324610139) := by simp only [q11EdgeS005G038082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G038082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G038082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G038082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G038082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2386883375144205298440556 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((77717363531425000000000 : Int) * 4 - (1 : Int) * 596720843786051324610139) * (2386883375144205298440556 : Int) = (-285851389660351324610139 : Int) * 596720843786051324610139 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G038082P02AtanReduced - ((q11EdgeS005G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-285851389660351324610139) (2386883375144205298440556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (77717363531425000000000 : Int) * (1 : Int) * (596720843786051324610139 : Int) = (19429340882856250000000 : Int) * 596720843786051324610139 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G038082P02AtanReduced * ((q11EdgeS005G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (19429340882856250000000) (596720843786051324610139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 596720843786051324610139 + (19429340882856250000000 : Int) * 1) * (596720843786051324610139 : Int) = (616150184668907574610139 : Int) * 1 * 596720843786051324610139 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G038082P02AtanReduced * ((q11EdgeS005G038082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (616150184668907574610139) (596720843786051324610139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2386883375144205298440556 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (596720843786051324610139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2464600738675630298440556 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (616150184668907574610139 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-285851389660351324610139 : Int) * 596720843786051324610139 * (2464600738675630298440556 : Int) = (-285851389660351324610139 : Int) * 2386883375144205298440556 * (616150184668907574610139 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G038082P02AtanReduced - ((q11EdgeS005G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P02AtanReduced * ((q11EdgeS005G038082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-285851389660351324610139) (2464600738675630298440556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G038082P02AtanRatio = N3.frac (-285851389660351324610139) (2464600738675630298440556) := by simp only [q11EdgeS005G038082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2464600738675630298440556 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2464600738675630298440556 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-285851389660351324610139 : Int) * 2464600738675630298440556 = (-285851389660351324610139 : Int) * 2464600738675630298440556 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G038082P02AtanReduced - ((q11EdgeS005G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G038082P02AtanReduced * ((q11EdgeS005G038082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G038082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G038082P02AtanDown_exact : rdn q11EdgeS005G038082P02AtanRatio = q11EdgeS005G038082P02AtanDown := by
  have hBridge1 : q11EdgeS005G038082P02AtanRatio = N3.frac (-285851389660351324610139) (2464600738675630298440556) := by simp only [q11EdgeS005G038082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2464600738675630298440556 : Nat) := by decide +kernel
  have hInt3 : (-127524479652 : Int) * 2464600738675630298440556 ≤ (-285851389660351324610139 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-285851389660351324610139 : Int) * 1099511627776 < ((-127524479652 : Int)+1) * 2464600738675630298440556 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G038082P02AtanRatio) = N3.frac (-127524479652) 1099511627776 := root129_rdn_cert (-127524479652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-127524479652 : Int) * 274877906944 = (-31881119913 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G038082P02AtanRatio) = q11EdgeS005G038082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G038082P02AtanUp_exact : rup q11EdgeS005G038082P02AtanRatio = q11EdgeS005G038082P02AtanUp := by
  have hBridge1 : q11EdgeS005G038082P02AtanRatio = N3.frac (-285851389660351324610139) (2464600738675630298440556) := by simp only [q11EdgeS005G038082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2464600738675630298440556 : Nat) := by decide +kernel
  have hInt3 : ((-127524479651 : Int)-1) * 2464600738675630298440556 < (-285851389660351324610139 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-285851389660351324610139 : Int) * 1099511627776 ≤ (-127524479651 : Int) * 2464600738675630298440556 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G038082P02AtanRatio) = N3.frac (-127524479651) 1099511627776 := root129_rup_cert (-127524479651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G038082P02AtanUp = N3.frac (-127524479651) (1099511627776) := by simp only [q11EdgeS005G038082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-127524479651 : Int) * 1099511627776 = (-127524479651 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G038082P02AtanRatio) = q11EdgeS005G038082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G038082P02AtanH0 : Rat := ((943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G038082P02AtanH1 : Rat := ((12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G038082P02AtanH2 : Rat := ((32898810838564749242035608875725362390430851473084640604954998846579917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G038082P02AtanH3 : Rat := ((62149085182019597926422950526137657604221849831 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G038082P02AtanH4 : Rat := ((821988848722893791462375 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G038082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G038082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G038082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G038082P02AtanP1 : Rat := ((1016405806907085127569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G038082P02AtanP2 : Rat := ((1033080764314442817217567959884869003849761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G038082P02AtanP3 : Rat := ((1050029287853209485962179225311509329582426907022280408795161009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G038082P02AtanP4 : Rat := ((1067255865596513347789749209739284498511678297856277355316378440789666347438659757121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G038082P02AtanP5 : Rat := ((1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G038082P02AtanP6 : Rat := ((1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G038082P02AtanH6_exact : hsum (-q11EdgeS005G038082P02AtanDown ^ 2) 6 0 = q11EdgeS005G038082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge8 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (-1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G038082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G038082P02AtanH5_exact : hsum (-q11EdgeS005G038082P02AtanDown ^ 2) 5 1 = q11EdgeS005G038082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge8 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (-1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G038082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1016405806907085127569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH6)) = q11EdgeS005G038082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P02AtanDown ^ 2) 5 0 q11EdgeS005G038082P02AtanH6 q11EdgeS005G038082P02AtanH5 q11EdgeS005G038082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e4bb13141e2abd29 : q11EdgeS005G038082P02AtanH4 = N3.frac (821988848722893791462375) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanH4_exact : hsum (-q11EdgeS005G038082P02AtanDown ^ 2) 4 2 = q11EdgeS005G038082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge8 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (-1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P02AtanH4 = N3.frac (821988848722893791462375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e4bb13141e2abd29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G038082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1016405806907085127569 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1016405806907085127569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH5) = N3.frac (-1016405806907085127569) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1016405806907085127569 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821988848722893791462375 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH5)) = N3.frac (821988848722893791462375) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821988848722893791462375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821988848722893791462375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH5)) = q11EdgeS005G038082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P02AtanDown ^ 2) 4 1 q11EdgeS005G038082P02AtanH5 q11EdgeS005G038082P02AtanH4 q11EdgeS005G038082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_46d65eb2248b1628 : q11EdgeS005G038082P02AtanH3 = N3.frac (62149085182019597926422950526137657604221849831) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanH3_exact : hsum (-q11EdgeS005G038082P02AtanDown ^ 2) 3 3 = q11EdgeS005G038082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge8 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (-1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P02AtanH3 = N3.frac (62149085182019597926422950526137657604221849831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_46d65eb2248b1628
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P02AtanH4 = N3.frac (821988848722893791462375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e4bb13141e2abd29
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1016405806907085127569 : Int) * (821988848722893791462375 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-92830471006090977163090304234304056659857375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH4) = N3.frac (-92830471006090977163090304234304056659857375) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-92830471006090977163090304234304056659857375 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62149085182019597926422950526137657604221849831 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH4)) = N3.frac (62149085182019597926422950526137657604221849831) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62149085182019597926422950526137657604221849831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62149085182019597926422950526137657604221849831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH4)) = q11EdgeS005G038082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P02AtanDown ^ 2) 3 2 q11EdgeS005G038082P02AtanH4 q11EdgeS005G038082P02AtanH3 q11EdgeS005G038082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_02d181d590685e14 : q11EdgeS005G038082P02AtanH2 = N3.frac (32898810838564749242035608875725362390430851473084640604954998846579917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanH2_exact : hsum (-q11EdgeS005G038082P02AtanDown ^ 2) 2 4 = q11EdgeS005G038082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge8 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (-1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P02AtanH2 = N3.frac (32898810838564749242035608875725362390430851473084640604954998846579917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_02d181d590685e14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P02AtanH3 = N3.frac (62149085182019597926422950526137657604221849831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_46d65eb2248b1628
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1016405806907085127569 : Int) * (62149085182019597926422950526137657604221849831 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-63168691072967796998830742296564519898022091097068938352929796090839 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH3) = N3.frac (-63168691072967796998830742296564519898022091097068938352929796090839) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-63168691072967796998830742296564519898022091097068938352929796090839 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32898810838564749242035608875725362390430851473084640604954998846579917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH3)) = N3.frac (32898810838564749242035608875725362390430851473084640604954998846579917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32898810838564749242035608875725362390430851473084640604954998846579917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32898810838564749242035608875725362390430851473084640604954998846579917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH3)) = q11EdgeS005G038082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P02AtanDown ^ 2) 2 3 q11EdgeS005G038082P02AtanH3 q11EdgeS005G038082P02AtanH2 q11EdgeS005G038082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_698ae9c85ababc14 : q11EdgeS005G038082P02AtanH1 = N3.frac (12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanH1_exact : hsum (-q11EdgeS005G038082P02AtanDown ^ 2) 1 5 = q11EdgeS005G038082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge8 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (-1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P02AtanH1 = N3.frac (12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_698ae9c85ababc14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P02AtanH2 = N3.frac (32898810838564749242035608875725362390430851473084640604954998846579917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_02d181d590685e14
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1016405806907085127569 : Int) * (32898810838564749242035608875725362390430851473084640604954998846579917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-33438542376654961862906997551110757129365885290099605133635885989467253344052293871298431773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH2) = N3.frac (-33438542376654961862906997551110757129365885290099605133635885989467253344052293871298431773) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-33438542376654961862906997551110757129365885290099605133635885989467253344052293871298431773 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH2)) = N3.frac (12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH2)) = q11EdgeS005G038082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P02AtanDown ^ 2) 1 4 q11EdgeS005G038082P02AtanH2 q11EdgeS005G038082P02AtanH1 q11EdgeS005G038082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c70fef032e97e4d4 : q11EdgeS005G038082P02AtanH0 = N3.frac (943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanH0_exact : hsum (-q11EdgeS005G038082P02AtanDown ^ 2) 0 6 = q11EdgeS005G038082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge8 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (-1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G038082P02AtanH0 = N3.frac (943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c70fef032e97e4d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G038082P02AtanH1 = N3.frac (12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_698ae9c85ababc14
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1016405806907085127569 : Int) * (12447825987090469405824904447948437200688947649111868488517717510054587046509997228475832540841 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4217347538882557324934158296138930480750392423036157736073618096182130216776574450434626832473453840862746629181843 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH1) = N3.frac (-4217347538882557324934158296138930480750392423036157736073618096182130216776574450434626832473453840862746629181843) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4217347538882557324934158296138930480750392423036157736073618096182130216776574450434626832473453840862746629181843 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH1)) = N3.frac (943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G038082P02AtanDown ^ 2)) * q11EdgeS005G038082P02AtanH1)) = q11EdgeS005G038082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G038082P02AtanDown ^ 2) 0 5 q11EdgeS005G038082P02AtanH1 q11EdgeS005G038082P02AtanH0 q11EdgeS005G038082P02AtanH1_exact hBridge33
theorem q11EdgeS005G038082P02AtanP0_exact : (q11EdgeS005G038082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G038082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G038082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G038082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e1e88ba2a566b21b : q11EdgeS005G038082P02AtanP1 = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanP1_exact : (q11EdgeS005G038082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G038082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G038082P02AtanP1 = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1e88ba2a566b21b
  have hBridge2 : q11EdgeS005G038082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G038082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge10 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1016405806907085127569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P02AtanP0 * (q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1016405806907085127569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1016405806907085127569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P02AtanP0 * (q11EdgeS005G038082P02AtanDown ^ 2)) = q11EdgeS005G038082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02AtanDown ^ 2) 0 q11EdgeS005G038082P02AtanP0 q11EdgeS005G038082P02AtanP1 q11EdgeS005G038082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d306941434944573 : q11EdgeS005G038082P02AtanP2 = N3.frac (1033080764314442817217567959884869003849761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanP2_exact : (q11EdgeS005G038082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G038082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G038082P02AtanP2 = N3.frac (1033080764314442817217567959884869003849761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d306941434944573
  have hBridge2 : q11EdgeS005G038082P02AtanP1 = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1e88ba2a566b21b
  have hBridge3 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge10 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1016405806907085127569 : Int) * (1016405806907085127569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1033080764314442817217567959884869003849761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P02AtanP1 * (q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (1033080764314442817217567959884869003849761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1033080764314442817217567959884869003849761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1033080764314442817217567959884869003849761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P02AtanP1 * (q11EdgeS005G038082P02AtanDown ^ 2)) = q11EdgeS005G038082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02AtanDown ^ 2) 1 q11EdgeS005G038082P02AtanP1 q11EdgeS005G038082P02AtanP2 q11EdgeS005G038082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6bb66052912cde6e : q11EdgeS005G038082P02AtanP3 = N3.frac (1050029287853209485962179225311509329582426907022280408795161009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanP3_exact : (q11EdgeS005G038082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G038082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G038082P02AtanP3 = N3.frac (1050029287853209485962179225311509329582426907022280408795161009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6bb66052912cde6e
  have hBridge2 : q11EdgeS005G038082P02AtanP2 = N3.frac (1033080764314442817217567959884869003849761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d306941434944573
  have hBridge3 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge10 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1033080764314442817217567959884869003849761 : Int) * (1016405806907085127569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1050029287853209485962179225311509329582426907022280408795161009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P02AtanP2 * (q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (1050029287853209485962179225311509329582426907022280408795161009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1050029287853209485962179225311509329582426907022280408795161009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1050029287853209485962179225311509329582426907022280408795161009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P02AtanP2 * (q11EdgeS005G038082P02AtanDown ^ 2)) = q11EdgeS005G038082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02AtanDown ^ 2) 2 q11EdgeS005G038082P02AtanP2 q11EdgeS005G038082P02AtanP3 q11EdgeS005G038082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5756d53d886c289 : q11EdgeS005G038082P02AtanP4 = N3.frac (1067255865596513347789749209739284498511678297856277355316378440789666347438659757121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanP4_exact : (q11EdgeS005G038082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G038082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G038082P02AtanP4 = N3.frac (1067255865596513347789749209739284498511678297856277355316378440789666347438659757121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a5756d53d886c289
  have hBridge2 : q11EdgeS005G038082P02AtanP3 = N3.frac (1050029287853209485962179225311509329582426907022280408795161009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6bb66052912cde6e
  have hBridge3 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge10 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1050029287853209485962179225311509329582426907022280408795161009 : Int) * (1016405806907085127569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1067255865596513347789749209739284498511678297856277355316378440789666347438659757121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P02AtanP3 * (q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (1067255865596513347789749209739284498511678297856277355316378440789666347438659757121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1067255865596513347789749209739284498511678297856277355316378440789666347438659757121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1067255865596513347789749209739284498511678297856277355316378440789666347438659757121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P02AtanP3 * (q11EdgeS005G038082P02AtanDown ^ 2)) = q11EdgeS005G038082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02AtanDown ^ 2) 3 q11EdgeS005G038082P02AtanP3 q11EdgeS005G038082P02AtanP4 q11EdgeS005G038082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_928589c00be3395e : q11EdgeS005G038082P02AtanP5 = N3.frac (1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanP5_exact : (q11EdgeS005G038082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G038082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G038082P02AtanP5 = N3.frac (1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_928589c00be3395e
  have hBridge2 : q11EdgeS005G038082P02AtanP4 = N3.frac (1067255865596513347789749209739284498511678297856277355316378440789666347438659757121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a5756d53d886c289
  have hBridge3 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge10 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1067255865596513347789749209739284498511678297856277355316378440789666347438659757121 : Int) * (1016405806907085127569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P02AtanP4 * (q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P02AtanP4 * (q11EdgeS005G038082P02AtanDown ^ 2)) = q11EdgeS005G038082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02AtanDown ^ 2) 4 q11EdgeS005G038082P02AtanP4 q11EdgeS005G038082P02AtanP5 q11EdgeS005G038082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9041387e4b136465 : q11EdgeS005G038082P02AtanP6 = N3.frac (1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanP6_exact : (q11EdgeS005G038082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G038082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G038082P02AtanP6 = N3.frac (1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9041387e4b136465
  have hBridge2 : q11EdgeS005G038082P02AtanP5 = N3.frac (1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_928589c00be3395e
  have hBridge3 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31881119913 : Int) * (-31881119913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1016405806907085127569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G038082P02AtanDown ^ 2) = (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanDown) := pow_two q11EdgeS005G038082P02AtanDown
  have hBridge10 : (q11EdgeS005G038082P02AtanDown ^ 2) = N3.frac (1016405806907085127569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1084765059247943743043375192424396436679943997308567556937142138186447178658242817859677206716488841168849 : Int) * (1016405806907085127569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G038082P02AtanP5 * (q11EdgeS005G038082P02AtanDown ^ 2)) = N3.frac (1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G038082P02AtanP5 * (q11EdgeS005G038082P02AtanDown ^ 2)) = q11EdgeS005G038082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G038082P02AtanDown ^ 2) 5 q11EdgeS005G038082P02AtanP5 q11EdgeS005G038082P02AtanP6 q11EdgeS005G038082P02AtanP5_exact hBridge19
def q11EdgeS005G038082P02AtanSeries : QI := ⟨((-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633 : Rat) / (5005 * 2 ^ 494)), ((-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G038082P02AtanShifted : QI := ⟨((3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799 : Rat) / (477313995361328125 * 2 ^ 494)), ((3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G038082P02AtanPositive : QI := ⟨((35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327 : Rat) / (477313995361328125 * 2 ^ 494)), ((35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G038082P02AtanValue : QI := ⟨((-396177291999 : Rat) / 274877906944), ((-1584709167993 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_86e4a468520071bd : q11EdgeS005G038082P02AtanSeries.lo = N3.frac (-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a03bd4eb3929be3d : q11EdgeS005G038082P02AtanSeries.hi = N3.frac (-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanSeries_exact : atser q11EdgeS005G038082P02AtanRatio = q11EdgeS005G038082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G038082P02AtanRatio q11EdgeS005G038082P02AtanDown q11EdgeS005G038082P02AtanUp q11EdgeS005G038082P02AtanH0 q11EdgeS005G038082P02AtanP6 q11EdgeS005G038082P02AtanSeries
    q11EdgeS005G038082P02AtanDown_exact q11EdgeS005G038082P02AtanUp_exact q11EdgeS005G038082P02AtanH0_exact q11EdgeS005G038082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P02AtanDown = N3.frac (-31881119913) (274877906944) := by simp only [q11EdgeS005G038082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G038082P02AtanUp = N3.frac (-127524479651) (1099511627776) := by simp only [q11EdgeS005G038082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G038082P02AtanH0 = N3.frac (943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c70fef032e97e4d4
  have hBridge7 : q11EdgeS005G038082P02AtanP6 = N3.frac (1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9041387e4b136465
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-31881119913 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G038082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-31881119913 : Int) * (943893426561859598720530244113566776703980833772538652711432191943480549909875055886721154925694828766046739387575917 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-30092379517311105179079286087527784798232507865956024953520632297318535930259907999572133684579927440734337921377967992267935221 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanH0) = N3.frac (-30092379517311105179079286087527784798232507865956024953520632297318535930259907999572133684579927440734337921377967992267935221) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G038082P02AtanDown) = N3.frac (31881119913) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31881119913) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31881119913 : Int) * (1102561505349518266140973548775959097007820006772932470036564641340941470231696155190468726884124784693817814044704374233898081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (35150895563505782819624225471087506343289509134648332239886996825166392128771225017008390836469229116878912719334755697586532229781586953 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G038082P02AtanDown) * q11EdgeS005G038082P02AtanP6) = N3.frac (35150895563505782819624225471087506343289509134648332239886996825166392128771225017008390836469229116878912719334755697586532229781586953) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (35150895563505782819624225471087506343289509134648332239886996825166392128771225017008390836469229116878912719334755697586532229781586953 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (35150895563505782819624225471087506343289509134648332239886996825166392128771225017008390836469229116878912719334755697586532229781586953 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G038082P02AtanDown) * q11EdgeS005G038082P02AtanP6) / (13 : Rat)) = N3.frac (35150895563505782819624225471087506343289509134648332239886996825166392128771225017008390836469229116878912719334755697586532229781586953) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-30092379517311105179079286087527784798232507865956024953520632297318535930259907999572133684579927440734337921377967992267935221 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (35150895563505782819624225471087506343289509134648332239886996825166392128771225017008390836469229116878912719334755697586532229781586953 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanH0) - (((-q11EdgeS005G038082P02AtanDown) * q11EdgeS005G038082P02AtanP6) / (13 : Rat))) = N3.frac (-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-30092379517311105179079286087527784798232507865956024953520632297318535930259907999572133684579927440734337921377967992267935221 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (35150895563505782819624225471087506343289509134648332239886996825166392128771225017008390836469229116878912719334755697586532229781586953 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29558306839833810006650916021695373865977121327377039598893272572959792735814999846897079108434116245056245849707824253768460508519739082666221926280823 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanH0) + (((-q11EdgeS005G038082P02AtanDown) * q11EdgeS005G038082P02AtanP6) / (13 : Rat))) = N3.frac (-29558306839833810006650916021695373865977121327377039598893272572959792735814999846897079108434116245056245849707824253768460508519739082666221926280823) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-127524479651 : Int) * 274877906944 - (-31881119913 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G038082P02AtanUp - q11EdgeS005G038082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-29558306839833810006650916021695373865977121327377039598893272572959792735814999846897079108434116245056245849707824253768460508519739082666221926280823 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanH0) + (((-q11EdgeS005G038082P02AtanDown) * q11EdgeS005G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P02AtanUp - q11EdgeS005G038082P02AtanDown)) = N3.frac (-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G038082P02AtanSeries.lo = N3.frac (-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86e4a468520071bd
  have hBridge53 : q11EdgeS005G038082P02AtanSeries.hi = N3.frac (-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a03bd4eb3929be3d
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanH0) - (((-q11EdgeS005G038082P02AtanDown) * q11EdgeS005G038082P02AtanP6) / (13 : Rat))) = q11EdgeS005G038082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G038082P02AtanDown * q11EdgeS005G038082P02AtanH0) + (((-q11EdgeS005G038082P02AtanDown) * q11EdgeS005G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G038082P02AtanUp - q11EdgeS005G038082P02AtanDown)) = q11EdgeS005G038082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_623b0f69605f3316 : q11EdgeS005G038082P02AtanShifted.lo = N3.frac (3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e886059b2378c33 : q11EdgeS005G038082P02AtanShifted.hi = N3.frac (3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanShifted_exact : atanS q11EdgeS005G038082P02AtanReduced = q11EdgeS005G038082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G038082P02AtanReduced q11EdgeS005G038082P02AtanRatio q11EdgeS005G038082P02AtanIndex q11EdgeS005G038082P02AtanSeries q11EdgeS005G038082P02AtanShifted
    q11EdgeS005G038082P02AtanIndex_exact q11EdgeS005G038082P02AtanRatio_exact q11EdgeS005G038082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G038082P02AtanSeries.lo = N3.frac (-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86e4a468520071bd
  have hBridge9 : q11EdgeS005G038082P02AtanSeries.hi = N3.frac (-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a03bd4eb3929be3d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-29558306839860876196234815474466484519589858707261372520926951788784505723370377968836232951697212706000327156127821016562348270406880712483153748234633 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G038082P02AtanSeries.lo) = N3.frac (3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-29558306839600989026484547222514614463834435714932881198237910851890425795213457470128595485634270727691613104387400802847541326404069279072544079670903 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G038082P02AtanSeries.hi) = N3.frac (3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G038082P02AtanShifted.lo = N3.frac (3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_623b0f69605f3316
  have hBridge21 : q11EdgeS005G038082P02AtanShifted.hi = N3.frac (3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e886059b2378c33
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G038082P02AtanSeries.lo) = q11EdgeS005G038082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G038082P02AtanSeries.hi) = q11EdgeS005G038082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G038082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_94932771b3bde981 : q11EdgeS005G038082P02AtanPositive.lo = N3.frac (35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edfd64f45fb2624a : q11EdgeS005G038082P02AtanPositive.hi = N3.frac (35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G038082P02AtanPositive_exact : atanP q11EdgeS005G038082P02AtanMagnitude = q11EdgeS005G038082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G038082P02AtanMagnitude q11EdgeS005G038082P02AtanReduced q11EdgeS005G038082P02AtanShifted q11EdgeS005G038082P02AtanPositive
    q11EdgeS005G038082P02AtanReduced_exact q11EdgeS005G038082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P02AtanMagnitude = N3.frac (596720843786051324610139) (77717363531425000000000) := by simp only [q11EdgeS005G038082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 77717363531425000000000 < (596720843786051324610139 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G038082P02AtanShifted.lo = N3.frac (3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_623b0f69605f3316
  have hBridge24 : q11EdgeS005G038082P02AtanShifted.hi = N3.frac (3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e886059b2378c33
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3161776351351676727801073599989822598782571751590755893388791909413080688532753804850563435872530858955392714448576277852512749000212099450489832491179570679897579833 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P02AtanShifted.hi) = N3.frac (35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3161776351326891955856813288699260351018730747853503371626857141984873002071587276220409456317700249833266562923243954702432276584084167305667229733214493541259353799 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P02AtanShifted.lo) = N3.frac (35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G038082P02AtanPositive.lo = N3.frac (35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94932771b3bde981
  have hBridge46 : q11EdgeS005G038082P02AtanPositive.hi = N3.frac (35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_edfd64f45fb2624a
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G038082P02AtanShifted.hi) = q11EdgeS005G038082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G038082P02AtanShifted.lo) = q11EdgeS005G038082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G038082P02AtanValue_exact : atanI q11EdgeS005G038082P02AtanArgument = q11EdgeS005G038082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G038082P02AtanArgument q11EdgeS005G038082P02AtanMagnitude q11EdgeS005G038082P02AtanPositive q11EdgeS005G038082P02AtanValue
    q11EdgeS005G038082P02AtanMagnitude_exact q11EdgeS005G038082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P02AtanArgument = N3.frac (-596720843786051324610139) (77717363531425000000000) := by simp only [q11EdgeS005G038082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (77717363531425000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-596720843786051324610139 : Int) * 1 < (0 : Int) * 77717363531425000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G038082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G038082P02AtanPositive.lo = N3.frac (35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_94932771b3bde981
  have hBridge10 : q11EdgeS005G038082P02AtanPositive.hi = N3.frac (35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_edfd64f45fb2624a
  have hBridge11 : (-q11EdgeS005G038082P02AtanPositive.hi) = N3.frac (-35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1584709167996 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21999668897442679677237127129717082471540379985159594544435467455183254518240332413710541723256963224031501594480599087390027297836115282726845845913162675809004027904 rfl
  have hInt14 : (-35186151673436137410952140208167064047559815165045948016284485186064571621891846695526603346192779230441641311893185777523668056952572310255609371089872748221829931321 : Int) * 1099511627776 < ((-1584709167996 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2413380312450353319739269956399788403884203927400062658767783455637035407998615912386539598356751331679332452804776143222030699468318885957501546086837324190995972095 rfl
  have hBridge15 : (rdn (-q11EdgeS005G038082P02AtanPositive.hi)) = N3.frac (-1584709167996) 1099511627776 := root129_rdn_cert (-1584709167996 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G038082P02AtanPositive.lo) = N3.frac (-35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1584709167993 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 424715556359362269368298269293569005931951508534491692275441903667771623365203240408611197634815078897104737179695698260526979888098241472945141142483832980266549247 rfl
  have hInt19 : (-35186151673411352638885814650827036634811092175878111140145427499073565649414663912342347917006753879689029753759784881595033414300017501957726478345385500239769968327 : Int) * 1099511627776 ≤ (-1584709167993 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23988333653533670727608098816823301869492632404025165510927809007152518302873745085688470123978899476813729310105679532351531017416335927211402250857516167019733450752 rfl
  have hBridge20 : (rup (-q11EdgeS005G038082P02AtanPositive.lo)) = N3.frac (-1584709167993) 1099511627776 := root129_rup_cert (-1584709167993 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G038082P02AtanValue.lo = N3.frac (-396177291999) (274877906944) := by simp only [q11EdgeS005G038082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G038082P02AtanValue.hi = N3.frac (-1584709167993) (1099511627776) := by simp only [q11EdgeS005G038082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1584709167996 : Int) * 274877906944 = (-396177291999 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G038082P02AtanPositive.hi)) = q11EdgeS005G038082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1584709167993 : Int) * 1099511627776 = (-1584709167993 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G038082P02AtanPositive.lo)) = q11EdgeS005G038082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G038082P02 : EV := ⟨⟨((440769003363 : Rat) / 549755813888), ((881538006727 : Rat) / 1099511627776)⟩, ⟨((-469938202399 : Rat) / 1099511627776), ((-234969101199 : Rat) / 549755813888)⟩, ⟨((-396177291999 : Rat) / 274877906944), ((-1584709167993 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G038082P02AtU_exact : edge q11EdgeS005G038082P02U q11EdgeS005G038082Y = q11EdgeS005G038082P02 := by
  refine q11Edge082_exact q11EdgeS005G038082P02U q11EdgeS005G038082Y q11EdgeS005G038082P02LogArgument q11EdgeS005G038082P02AtanArgument q11EdgeS005G038082P02LogValue q11EdgeS005G038082P02AtanValue q11EdgeS005G038082P02
    q11EdgeS005G038082P02LogArgument_exact q11EdgeS005G038082P02AtanArgument_exact q11EdgeS005G038082P02LogValue_exact q11EdgeS005G038082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G038082P02U = N3.frac (-596720843786051324610139) (922664708991158604445000) := by simp only [q11EdgeS005G038082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (922664708991158604445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-596720843786051324610139 : Int) * 1 < (0 : Int) * 922664708991158604445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G038082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (184532941798231720889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 184532941798231720889 ≤ (15543472706285000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G038082P02LogValue.lo = N3.frac (-469938202399) (549755813888) := by simp only [q11EdgeS005G038082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G038082P02LogValue.hi = N3.frac (-234969101199) (274877906944) := by simp only [q11EdgeS005G038082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-469938202399 : Int) * (1099511627776 : Int) = (-469938202399 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.lo) = N3.frac (-469938202399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-234969101199 : Int) * (549755813888 : Int) = (-234969101199 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.hi) = N3.frac (-234969101199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G038082P02AtanValue.lo = N3.frac (-396177291999) (274877906944) := by simp only [q11EdgeS005G038082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G038082P02AtanValue.hi = N3.frac (-1584709167993) (1099511627776) := by simp only [q11EdgeS005G038082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-234969101199 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-784724915087 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.hi) - (1 : Rat)) = N3.frac (-784724915087) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-596720843786051324610139 : Int) * (-784724915087 : Int) * (507240288037169069982755229532160000 : Int) = (468261713470652117299715200154267093 : Int) * 922664708991158604445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.hi) - (1 : Rat))) = N3.frac (468261713470652117299715200154267093) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (15543472706285000000 : Int) * (-396177291999 : Int) * (792562950058076671848055046144 : Int) = (-96218295703693112617401796875 : Int) * 184532941798231720889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G038082Y * q11EdgeS005G038082P02AtanValue.lo) = N3.frac (-96218295703693112617401796875) (792562950058076671848055046144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (792562950058076671848055046144 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (507240288037169069982755229532160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((468261713470652117299715200154267093 : Int) * 792562950058076671848055046144 + (-96218295703693112617401796875 : Int) * 507240288037169069982755229532160000) * (507240288037169069982755229532160000 : Int) = (406682004220288525224578050154267093 : Int) * 507240288037169069982755229532160000 * 792562950058076671848055046144 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P02AtanValue.lo)) = N3.frac (406682004220288525224578050154267093) (507240288037169069982755229532160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-469938202399 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1569449830175 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1569449830175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (922664708991158604445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-596720843786051324610139 : Int) * (-1569449830175 : Int) * (40579223042973525598620418362572800 : Int) = (37460937077676038217728658065325773 : Int) * 922664708991158604445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.lo) - (1 : Rat))) = N3.frac (37460937077676038217728658065325773) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (184532941798231720889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (15543472706285000000 : Int) * (-1584709167993 : Int) * (3170251800232306687392220184576 : Int) = (-384873182814043850186500078125 : Int) * 184532941798231720889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G038082Y * q11EdgeS005G038082P02AtanValue.hi) = N3.frac (-384873182814043850186500078125) (3170251800232306687392220184576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3170251800232306687392220184576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (40579223042973525598620418362572800 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((37460937077676038217728658065325773 : Int) * 3170251800232306687392220184576 + (-384873182814043850186500078125 : Int) * 40579223042973525598620418362572800) * (40579223042973525598620418362572800 : Int) = (32534560337656276935341457065325773 : Int) * 40579223042973525598620418362572800 * 3170251800232306687392220184576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P02AtanValue.hi)) = N3.frac (32534560337656276935341457065325773) (40579223042973525598620418362572800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (507240288037169069982755229532160000 : Nat) := by decide +kernel
  have hInt79 : (881538006726 : Int) * 507240288037169069982755229532160000 ≤ (406682004220288525224578050154267093 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (406682004220288525224578050154267093 : Int) * 1099511627776 < ((881538006726 : Int)+1) * 507240288037169069982755229532160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P02AtanValue.lo))) = N3.frac (881538006726) 1099511627776 := root129_rdn_cert (881538006726 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (40579223042973525598620418362572800 : Nat) := by decide +kernel
  have hInt83 : ((881538006727 : Int)-1) * 40579223042973525598620418362572800 < (32534560337656276935341457065325773 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (32534560337656276935341457065325773 : Int) * 1099511627776 ≤ (881538006727 : Int) * 40579223042973525598620418362572800 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P02AtanValue.hi))) = N3.frac (881538006727) 1099511627776 := root129_rup_cert (881538006727 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G038082P02.g.lo = N3.frac (440769003363) (549755813888) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (881538006726 : Int) * 549755813888 = (440769003363 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P02AtanValue.lo))) = q11EdgeS005G038082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G038082P02.g.hi = N3.frac (881538006727) (1099511627776) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (881538006727 : Int) * 1099511627776 = (881538006727 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G038082Y * q11EdgeS005G038082P02AtanValue.hi))) = q11EdgeS005G038082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G038082P02.l.lo = N3.frac (-469938202399) (1099511627776) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-469938202399 : Int) * 1099511627776 = (-469938202399 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.lo) = q11EdgeS005G038082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G038082P02.l.hi = N3.frac (-234969101199) (549755813888) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-234969101199 : Int) * 549755813888 = (-234969101199 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G038082P02LogValue.hi) = q11EdgeS005G038082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G038082P02.a.lo = N3.frac (-396177291999) (274877906944) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-396177291999 : Int) * 274877906944 = (-396177291999 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G038082P02AtanValue.lo = q11EdgeS005G038082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G038082P02.a.hi = N3.frac (-1584709167993) (1099511627776) := by simp only [q11EdgeS005G038082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1584709167993 : Int) * 1099511627776 = (-1584709167993 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G038082P02AtanValue.hi = q11EdgeS005G038082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G038082P02_exact : edge (q11EdgeS005G038082X - pinnedEdge 2) q11EdgeS005G038082Y = q11EdgeS005G038082P02 := by
  rw [q11EdgeS005G038082P02U_exact]
  exact q11EdgeS005G038082P02AtU_exact

end Li2Lean.P0.Q11Data
end
